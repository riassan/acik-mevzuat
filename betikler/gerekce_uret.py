#!/usr/bin/env python3
"""TBMM (www.tbmm.gov.tr / cdn.tbmm.gov.tr / www5.tbmm.gov.tr) açık kaynaklarından
kanunların Genel Gerekçe, Madde Gerekçeleri ve Komisyon Raporu notlarını çıkarır;
Tasarı -> Kabul Edilen Kanun teselsül eşleştirmesini yaparak
kanunlar/<slug>/gerekce.json ve gerekce-indeks.json dosyalarını üretir.

Güvenlik ve kapsam:
- Yalnızca herkese açık, CAPTCHA gerektirmeyen resmî TBMM uç noktaları kullanılır:
  * www.tbmm.gov.tr/Yasama/KanunTeklifi/<guid>
  * www.tbmm.gov.tr/Yasama/KomisyonRaporlari-Sonuc-Sayfa
  * cdn.tbmm.gov.tr/KKBSPublicFile/.../DosyaKomisyonRaporunuVerdi/...
  * www5.tbmm.gov.tr/develop/owa/kanunlar_erisim.sorgula (1999 öncesi ve tam PDF yedeği)
- mevzuat.tbmm.gov.tr veya www5.tbmm.gov.tr/sirasayi/... kullanılmaz.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import logging
import re
import sys
import time
import unicodedata
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import requests
from bs4 import BeautifulSoup
from pypdf import PdfReader

logging.getLogger("pypdf").setLevel(logging.ERROR)

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")

ROOT = Path(__file__).resolve().parents[1]
LAWS_DIR = ROOT / "kanunlar"
INDEX_PATH = ROOT / "indeks.json"
TARIHCE_INDEX_PATH = ROOT / "tarihce-indeks.json"
GEREKCE_INDEX_PATH = ROOT / "gerekce-indeks.json"

SCHEMA_VERSION = 1
TBMM_BASE = "https://www.tbmm.gov.tr"
TBMM5_BASE = "https://www5.tbmm.gov.tr"
BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0 Safari/537.36"
)

# Çekirdek hedef kanun numaraları (tarihce-indeks.json + ek temel kanunlar)
EXTRA_CORE_LAW_NUMBERS = [
    "6331", "5651", "6458", "7036", "5941", "492", "2872", "5018",
]

TURKISH_STOP = {
    "ve", "veya", "ile", "bir", "bu", "da", "de", "icin", "gibi", "olan", "olarak",
    "gore", "kadar", "halinde", "madde", "maddenin", "fikra", "fikrasinda", "fikrasinin",
    "uyarinca", "uzere", "ancak", "daha", "her", "kendi", "ilgili", "hakkinda", "olarak",
    "tarafindan", "suretiyle", "uzerine", "icinde", "disinda", "sonra", "once", "gerek",
    "buna", "bunu", "bundan", "ise", "idi", "olur", "olabilir", "edilir", "yapilir",
    "alinir", "verilir", "karar", "kanun", "kanunu", "kanunun", "tasari", "tasarinin",
    "hukmu", "hukumleri", "hukum", "bend", "bendi", "bendinde", "sayili", "tarihli",
    "nci", "ncu", "inci", "uncu", "maddesi", "maddesinde", "maddesinin", "dair", "degisik",
}

ONEK_MAP = {
    "geçici": "gecici", "gecici": "gecici",
    "ek": "ek",
    "mükerrer": "mukerrer", "mukerrer": "mukerrer",
    "muvakkat": "gecici",
}

MULGA_SLUG_RE = re.compile(r"yururlukten-kaldiril|mulga", re.I)


def norm_tr(s: str) -> str:
    return str(s or "").replace("İ", "i").replace("I", "i").replace("ı", "i").lower()


def ascii_fold(s: str) -> str:
    s = str(s or "").translate(str.maketrans({
        "ç": "c", "Ç": "c", "ğ": "g", "Ğ": "g", "ı": "i", "İ": "i",
        "ö": "o", "Ö": "o", "ş": "s", "Ş": "s", "ü": "u", "Ü": "u",
        "â": "a", "Â": "a", "î": "i", "Î": "i", "û": "u", "Û": "u",
    }))
    return unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()


def clean_ws(s: str) -> str:
    s = str(s or "").replace("\u00ad", "").replace("\u200b", "").replace("\ufeff", "").replace("\u00a0", " ")
    return re.sub(r"[ \t\r]+", " ", s).strip()


def title_overlap_score(a: str, b: str) -> float:
    ta = {w for w in re.findall(r"[a-z]{3,}", ascii_fold(a)) if w not in {"kanun", "kanunu", "hakkinda", "bazi", "degisiklik", "yapilmasi", "dair", "sayili"}}
    tb = {w for w in re.findall(r"[a-z]{3,}", ascii_fold(b)) if w not in {"kanun", "kanunu", "hakkinda", "bazi", "degisiklik", "yapilmasi", "dair", "sayili"}}
    if not ta or not tb:
        return 0.0
    return len(ta & tb) / min(len(ta), len(tb))


def tokenize_sig(s: str) -> set[str]:
    words = re.findall(r"[a-z0-9]{3,}", ascii_fold(s))
    return {w for w in words if w not in TURKISH_STOP}


def dice_similarity(a: set[str], b: set[str]) -> float:
    if not a or not b:
        return 0.0
    return (2.0 * len(a & b)) / (len(a) + len(b))


def canonical_key_simple(raw_prefix: str, raw_num: str) -> str:
    p = "".join(ONEK_MAP.get(w, "") for w in norm_tr(raw_prefix).split() if w in ONEK_MAP)
    num = norm_tr(raw_num).replace("l", "1").replace(" ", "")
    return f"{p}{num}"


def parse_md_articles_basic(raw_md: str) -> dict[str, dict[str, str]]:
    """metin.md dosyasından madde anahtarı -> {title, text} çıkarır."""
    # UYAP HTML->MD dönüşümünde bölünen "Madde\n1 -" ve "Geçici\nMadde\n1 -" başlıklarını birleştir
    raw_md = re.sub(r"(?im)^(Geçici|Ek|Mükerrer|Muvakkat)[ \t]*\n+[ \t]*(Madde\b)", r"\1 \2", raw_md)
    raw_md = re.sub(r"(?im)^((?:(?:Geçici|Ek|Mükerrer|Muvakkat)[ \t]+)?Madde)[ \t]*\n+[ \t]*(\d+(?:/[a-zçğıöşü]+)?)", r"\1 \2", raw_md)
    head_re = re.compile(
        r"^(?:\*\*)?((?:(?:geçici|ek|mükerrer|muvakkat)\s+)*)madde\s+(\d+(?:/[a-zçğıöşü]+)?)\s*[-–—.:]*\s*(.*?)(?:\*\*)?$",
        re.I,
    )
    tail_re = re.compile(
        r"(?:KANUNA|KHK['’]?YE|KARARNAMEYE)\s+EK\s+VE\s+DEĞİŞİKLİK\s+GETİREN|"
        r"YÜRÜRLÜĞE\s+GİRİŞ\s+TARİH(?:İNİ|LERİNİ|İ)\s+GÖSTERİR",
        re.I,
    )
    arts: dict[str, dict[str, Any]] = {}
    cur_k: str | None = None
    pending_line = ""
    in_gecici_section = False
    in_ek_section = False
    for raw_ln in raw_md.splitlines():
        s = raw_ln.strip()
        if not s:
            continue
        plain = s.replace("**", "").strip()
        if re.match(r"^\[\^\d+\]:", plain):
            break
        if tail_re.search(plain):
            break
        norm_p = norm_tr(re.sub(r"\s+", " ", plain)).strip("# ").strip()
        if norm_p in ("gecici maddeler", "geçici maddeler"):
            in_gecici_section = True
            in_ek_section = False
            pending_line = ""
            continue
        if norm_p in ("ek maddeler",):
            in_ek_section = True
            in_gecici_section = False
            pending_line = ""
            continue
        m = head_re.match(plain)
        if m:
            pfx, num, rest = m.group(1), m.group(2), m.group(3).strip()
            if not pfx.strip():
                if in_gecici_section:
                    pfx = "geçici "
                elif in_ek_section:
                    pfx = "ek "
            k = canonical_key_simple(pfx, num)
            rest_clean = re.sub(r"\([^)]*(?:Değişik|Ek|Mülga|İptal|Yeniden)[^)]*\)", "", rest, flags=re.I)
            rest_clean = re.sub(r"\[\^?\d+\]", "", rest_clean).strip()
            title = pending_line
            if k not in arts:
                arts[k] = {"title": title, "lines": [rest_clean] if rest_clean else []}
            cur_k = k
            pending_line = ""
            continue
        if pending_line and cur_k:
            arts[cur_k]["lines"].append(pending_line)
            pending_line = ""
        clean_ln = re.sub(r"\[\^?\d+\]", "", plain).strip()
        if plain.startswith("#"):
            pending_line = re.sub(r"^#+\s*", "", clean_ln).strip()
            continue
        if (
            len(clean_ln) < 75
            and not re.search(r"[.;:,!?]\s*$", clean_ln)
            and not re.match(r"^\(?[0-9a-zçğıöşü]+[.)]\s+", clean_ln)
            and not re.match(r"^(?:BİRİNCİ|İKİNCİ|ÜÇÜNCÜ|DÖRDÜNCÜ|BEŞİNCİ|ALTINCI|YEDİNCİ|SEKİZİNCİ|DOKUZUNCU|ONUNCU)\s+(?:KİTAP|KISIM|BÖLÜM|AYIRIM)\b", clean_ln, re.I)
        ):
            pending_line = clean_ln
            continue
        if cur_k and clean_ln:
            arts[cur_k]["lines"].append(clean_ln)
    if pending_line and cur_k:
        arts[cur_k]["lines"].append(pending_line)

    out: dict[str, dict[str, str]] = {}
    for k, v in arts.items():
        txt = " ".join(v["lines"])
        out[k] = {"title": v["title"], "text": txt[:6000]}
    return out


def extract_enactment_year(raw_md: str, tarihce_data: dict[str, Any] | None = None) -> int | None:
    if tarihce_data:
        tb = tarihce_data.get("tbmm") or {}
        for fld in ("kabul_tarihi", "yayim_tarihi"):
            val = str(tb.get(fld) or "")
            m = re.match(r"^((?:19|20)\d{2})", val)
            if m:
                return int(m.group(1))
    head = raw_md[:2500]
    m = re.search(r"Kabul\s+Tarihi\s*[:\-–]?\s*\d{1,2}[./]\d{1,2}[./]((?:19|20)\d{2})", head, re.I)
    if m:
        return int(m.group(1))
    m2 = re.search(r"\b\d{1,2}[./]\d{1,2}[./]((?:19|20)\d{2})\b", head)
    if m2:
        return int(m2.group(1))
    return None


def _is_running_header_or_pagenum(line: str) -> bool:
    s = line.strip()
    if not s:
        return True
    # Sayfa numaraları: — 51 —, -46-, - 12 -, 51
    if re.match(r"^[—–\-•·*]{0,2}\s*\d{1,4}\s*[—–\-•·*]{0,2}$", s):
        return True
    # TBMM PDF matbaa demet damgaları ("demet 387 /")
    if re.match(r"^demet\s+\d+\s*/?\s*$", s, re.I):
        return True
    # TBMM üst başlık / alt başlık satırları
    if re.match(r"^(?:T\.?B\.?M\.?M\.?|Türkiye\s+Büyük\s+Millet\s+Meclisi)\s*\(?\s*S\.?\s*Sayısı\s*:", s, re.I):
        return True
    if re.match(r"^Dönem\s*:\s*\d+\s+Yasama\s+Yılı\s*:\s*\d+", s, re.I):
        return True
    if re.match(r"^\(?\s*S\.?\s*Sayısı\s*:\s*\d+(?:\s*'?(?:y[ae]|e)\s*\d+\s*(?:inci|ıncı|üncü|uncu)?\s*Ek)?\s*\)?$", s, re.I):
        return True
    if re.match(r"^(?:DANIŞMA\s+MECLİSİ|MİLL[İÎ]\s+GÜVENLİK\s+KONSEYİ|CUMHURİYET\s+SENATOSU|MİLLET\s+MECLİSİ)\s*\(?\s*S\.?\s*Sayısı\s*:", s, re.I):
        return True
    return False


def normalize_raw_text(raw: str, is_pdf: bool = False) -> str:
    """HTML veya PDF'den çıkarılan ham metni temiz satır/paragraf akışına çevirir."""
    t = str(raw or "").replace("\r\n", "\n").replace("\r", "\n").replace("\u00a0", " ")
    # Windows-1252/Latin-1 olarak çıkarılmış Türkçe PDF karakterlerini (5718, 6085, 6102 vb.) düzelt
    if sum(t.count(ch) for ch in "ýþðÝÞÐ") >= 3:
        t = (
            t.replace("ý", "ı")
            .replace("þ", "ş")
            .replace("ð", "ğ")
            .replace("Ý", "İ")
            .replace("Þ", "Ş")
            .replace("Ð", "Ğ")
        )
    # Yumuşak tireleri satır sonu kırılmalarıyla birlikte birleştir
    t = re.sub(r"\u00ad[ \t]*\n+[ \t]*", "", t)
    t = t.replace("\u00ad", "").replace("\u200b", "").replace("\ufeff", "")
    # Satır sonu tirelemesi ("tamam -\nlayıcısı" veya "uygulan-\nması")
    if is_pdf:
        t = re.sub(r"([a-zçğıöşüâîû])[ \t]*-[ \t]*\n+[ \t]*([a-zçğıöşüâîû])", r"\1\2", t)
    else:
        t = re.sub(r"([a-zçğıöşüâîû])-\n([a-zçğıöşüâîû])", r"\1\2", t)
    # Tekrarlı boşlukları ve başlık/sayfa no satırlarını temizle
    lines_out: list[str] = []
    blank_seen = False
    for ln in t.split("\n"):
        s = re.sub(r"[ \t]+", " ", ln).strip()
        if not s:
            if not blank_seen and lines_out:
                lines_out.append("")
                blank_seen = True
            continue
        if _is_running_header_or_pagenum(s):
            continue
        lines_out.append(s)
        blank_seen = False
    return "\n".join(lines_out)


def html_bytes_to_text(data: bytes) -> tuple[str, list[str]]:
    """TBMM HTML dosyasını doğru kodlamayla çözüp temiz metin ve göreli linkleri döndürür."""
    head = data[:3000].decode("ascii", "ignore").lower()
    if "charset=utf-8" in head or "charset=\"utf-8\"" in head:
        enc = "utf-8"
    elif "windows-1254" in head or "iso-8859-9" in head:
        enc = "windows-1254"
    else:
        try:
            data.decode("utf-8")
            enc = "utf-8"
        except UnicodeDecodeError:
            enc = "windows-1254"
    html_str = data.decode(enc, errors="replace")
    rel_links = sorted({
        m.group(1) for m in re.finditer(r'href=["\']?([^"\'\s>]+\.htm[l]?)["\'\s>]', html_str, re.I)
        if not m.group(1).lower().startswith(("http://", "https://", "mailto:", "#"))
    })
    soup = BeautifulSoup(html_str, "html.parser")
    for tag in soup(["script", "style", "noscript", "head"]):
        tag.decompose()
    # Blok elemanlarının sonuna boş satır ekleyerek paragraf ayrımını koru
    for blk in soup.find_all(["p", "div", "tr", "h1", "h2", "h3", "h4", "li"]):
        blk.append("\n\n")
    for br in soup.find_all("br"):
        br.replace_with("\n")
    plain = soup.get_text("")
    return normalize_raw_text(plain, is_pdf=False), rel_links


def pdf_bytes_to_text(data: bytes, max_pages: int = 1200) -> tuple[str, int]:
    """PDF dosyasından tüm sayfaların temiz metnini çıkarır."""
    reader = PdfReader(io.BytesIO(data))
    total = len(reader.pages)
    limit = min(total, max_pages)
    chunks: list[str] = []
    for i in range(limit):
        try:
            pg_txt = reader.pages[i].extract_text() or ""
        except Exception:
            pg_txt = ""
        if pg_txt.strip():
            chunks.append(pg_txt)
    full = "\n\n".join(chunks)
    return normalize_raw_text(full, is_pdf=True), total


_PARA_START_RE = re.compile(
    r"^(?:"
    r"(?:I{1,3}V?|VI{0,3}|IX|X{0,3}|[A-ZÇĞİÖŞÜ])[.)]\s+"
    r"|\(\d{1,3}\)\s+"
    r"|\d{1,3}[.)]\s+"
    r"|[a-zçğıöşü]\)\s+"
    r"|(?:BİRİNCİ|İKİNCİ|ÜÇÜNCÜ|DÖRDÜNCÜ|BEŞİNCİ|ALTINCI|YEDİNCİ|SEKİZİNCİ|DOKUZUNCU|ONUNCU|ONBİRİNCİ|ONİKİNCİ)\s+(?:KİTAP|KISIM|BÖLÜM|AYIRIM)\b"
    r"|[-•–—]\s+"
    r")",
)


def reflow_paragraphs(raw: str) -> str:
    """Satır sarmalarını düzgün paragraflara birleştirir; gerçek paragraf ve alt başlıkları korur."""
    t = str(raw or "").strip()
    if not t:
        return ""
    raw_lines = t.split("\n")
    paras: list[str] = []
    cur: list[str] = []

    def flush() -> None:
        if cur:
            p = re.sub(r"[ \t]+", " ", " ".join(cur)).strip()
            p = re.sub(r"([a-zçğıöşüâîû])\s+([.,;:!?])", r"\1\2", p)
            if p and not _is_running_header_or_pagenum(p):
                paras.append(p)
            cur.clear()

    for ln in raw_lines:
        s = ln.strip()
        if not s:
            flush()
            continue
        if _is_running_header_or_pagenum(s):
            continue
        # Paragrafı kesin başlatan desenler (madde başlığı, alt başlık, fıkra/bent)
        is_short_heading = (
            len(s) <= 85
            and not re.search(r"[.,;:!?…”\"')]\s*$", s)
            and (s.isupper() or bool(re.match(r"^(?:[IVXLC]+[.)]|[A-ZÇĞİÖŞÜ][.)]|\d+[.)])\s+[A-ZÇĞİÖŞÜ]", s)))
        )
        if _PARA_START_RE.match(s) or is_short_heading:
            flush()
            cur.append(s)
            if is_short_heading:
                flush()
            continue
        if cur:
            prev = cur[-1]
            # Önceki satır cümle sonu noktalama ile bitiyorsa ve satır belirgin kısa idiyse (paragraf sonu) böl
            if re.search(r"[.!?…”\"')]\s*$", prev) and len(prev) <= 72 and len(s) >= 20 and s[0].isupper():
                flush()
        cur.append(s)
    flush()
    return "\n\n".join(paras).strip()


# ---- Bölüm Sınırlarını Bulma ----
_GENEL_START_RE = re.compile(r"(?im)^\s*GENEL\s+GEREK[ÇC]E\s*:?\s*$")
_MADDE_GER_START_RE = re.compile(
    r"(?im)^\s*(?:(?:ADALET\s+)?KOMİSYONUN(?:UN)?\s+KABUL\s+ETTİĞİ\s+)?M[AN][DB]{2}[EC](?:LER[İI]N)?\s+GEREK[ÇC]ELER[İI]\s*:?\s*$"
)
_KOM_GER_START_RE = re.compile(
    r"(?im)^\s*(?:ADALET\s+|ANAYASA\s+|İÇİŞLERİ\s+|PLAN\s+VE\s+BÜTÇE\s+|SAĞLIK[^:\n]{0,40})?KOMİSYONUN(?:UN)?\s+KABUL\s+ETTİĞİ\s+MADDELERİN\s+GEREK[ÇC]ELER[İI]\s*:?\s*$"
)
_HUKUMET_METIN_RE = re.compile(r"(?im)^\s*H[ÜU]K[ÜU]MET[İI]N\s+TEKL[İI]F\s+ETT[İI][ĞG][İI]\s+MET[İI]N\s*$")
_KOM_METIN_RE = re.compile(
    r"(?im)^\s*(?:(?:ADALET|ANAYASA|PLAN\s+VE\s+BÜTÇE|SAĞLIK|MİLL[İÎ]\s+EĞİTİM|ÇEVRE|BAYINDIRLIK|İÇİŞLERİ|DIŞİŞLERİ|TARIM|SANAYİ|TÜRKİYE\s+BÜYÜK\s+MİLLET\s+MECLİSİ)[^\n]{0,45})?KOMİSYON(?:UNUN|UN)?\s+KABUL\s+ETT[İI][ĞG][İI]\s+MET[İI]N\s*$"
)
_KOM_RAPOR_RE = re.compile(
    r"(?im)^\s*(?:ADALET|ANAYASA|PLAN\s+VE\s+BÜTÇE|SAĞLIK[^\n]{0,40}|ESAS)\s+KOMİSYONU\s+RAPORU\s*$"
)
_TASARI_HEADER_RE = re.compile(
    r"(?im)^\s*(?:GEREK[ÇC]E\s*\(\s*)?((?:(?:GE[ÇC][İI]C[İI]|EK|M[ÜU]KERRER)\s+)?M[AN][DB]{2}[EC])\s*(\d+(?:/[a-zçğıöşü]+)?)\s*(?:\)\s*:|[-–—.:]+|\s*\([^)]{1,110}\)|\s*$)",
)
_GEREKCE_MADDE_PAREN_RE = re.compile(
    r"(?im)^\s*GEREK[ÇC]E\s*\(\s*((?:(?:GE[ÇC][İI]C[İI]|EK|M[ÜU]KERRER)\s+)?MADDE)\s+(\d+(?:/[a-zçğıöşü]+)?)\s*\)\s*:?\s*(.*)$"
)
_TASARI_ALT_HEAD_RE = re.compile(
    r"(?im)^\s*M[AN][DB]{2}[EC]\s*(\d+(?:/[a-zçğıöşü]+)?)\s*(?:[-–—.:]+\s*|\s*\(([^)]{1,120})\)\s*|\s*$)(.*)$"
)
_EK_GECICI_GER_HEAD_RE = re.compile(
    r"(?im)^\s*(GE[ÇC][İI]C[İI]|EK|M[ÜU]KERRER)\s+M[AN][DB]{2}[EC]\s*(\d+(?:/[a-zçğıöşü]+)?)\s*(?:[-–—.:]+\s*|\s*\(([^)]{1,120})\)\s*|\s*$)(.*)$"
)
_SECTION_END_RE = re.compile(
    r"(?im)^\s*(?:"
    r"H[ÜU]K[ÜU]MET[İI]N\s+TEKL[İI]F\s+ETT[İI][ĞG][İI]\s+MET[İI]N"
    r"|(?:(?:ADALET|ANAYASA|PLAN\s+VE\s+BÜTÇE|SAĞLIK|İÇİŞLERİ)[^\n]{0,45})?KOMİSYON(?:UNUN|UN)?\s+KABUL\s+ETT[İI][ĞG][İI]\s+MET[İI]N"
    r"|(?:ADALET|ANAYASA|PLAN\s+VE\s+BÜTÇE|SAĞLIK[^\n]{0,40}|ALT|ESAS)\s+KOMİSYONU(?:NUN)?\s+RAPORU"
    r"|YÜRÜRLÜĞE\s+GİRİŞ\s+TARİH"
    r"|MUHALEFET\s+ŞERH[İI]"
    r"|KARŞI\s+OY\s+YAZI"
    r"|BAŞKAN\s+VEKİLİ|KÂTİP\s+ÜYE"
    r"|T\.?C\.?\s*$|BAŞBAKANLIK\s*$"
    r"|Kanunlar\s+ve\s+Kararlar\s+Genel\s+Müdürlüğü"
    r")\s*"
)


def _find_first(pattern: re.Pattern[str], text: str, start: int = 0) -> int:
    m = pattern.search(text, start)
    return m.start() if m else -1


def extract_genel_gerekce(text: str) -> str:
    """Rapor metninden Genel Gerekçe bölümünü çıkarır."""
    pos = _find_first(_GENEL_START_RE, text)
    if pos < 0:
        # Bazı PDF'lerde aynı satırda boşluk/numara ile geçer: "I. GENEL GEREKÇE"
        m = re.search(r"(?im)^\s*(?:[IVX]+[.)]\s*)?(?:BÖLÜM\s*:\s*)?GENEL\s+GEREK[ÇC]E\b.*$", text)
        if m and len(m.group(0)) < 60:
            pos = m.start()
    if pos < 0:
        return ""
    line_end = text.find("\n", pos)
    start = line_end + 1 if line_end >= 0 else pos
    stops = []
    for pat in (_MADDE_GER_START_RE, _KOM_GER_START_RE, _HUKUMET_METIN_RE, _KOM_METIN_RE, _KOM_RAPOR_RE):
        sp = _find_first(pat, text, start)
        if sp > start:
            stops.append(sp)
    # Ayrıca doğrudan "Madde 1. -" veya "Madde 1 -" başlıyorsa
    m_m1 = re.search(r"(?im)^\s*M[AN][DB]{2}[EC]\s*1\s*(?:[-–—.:]|\s+\([^)]+\))", text[start:])
    if m_m1 and m_m1.start() > 200:
        stops.append(start + m_m1.start())
    end = min(stops) if stops else min(len(text), start + 180_000)
    chunk = text[start:end].strip()
    # Başa/sona karışan "Genel Gerekçe" başlık artıklarını ve imza/evrak kırıntılarını temizle
    if len(chunk) > 160_000:
        chunk = chunk[:160_000].rsplit("\n\n", 1)[0]
    return reflow_paragraphs(chunk)


def _strip_leading_ger_sep(txt: str) -> str:
    return re.sub(r"^\s*[-–—.:]+\s*", "", txt).strip()


def parse_gerekce_paren_section(section_text: str) -> dict[str, str]:
    """5237 TCK tarzı 'GEREKÇE (MADDE 1) :' bloklarını ayrıştırır."""
    out: dict[str, list[str]] = {}
    cur_k: str | None = None
    for ln in section_text.split("\n"):
        s = ln.strip()
        if not s:
            if cur_k and out[cur_k] and out[cur_k][-1] != "":
                out[cur_k].append("")
            continue
        if _SECTION_END_RE.match(s):
            if cur_k:
                break
            continue
        mp = _GEREKCE_MADDE_PAREN_RE.match(s)
        if mp:
            m_type = mp.group(1)
            pfx = m_type.replace("MADDE", "").replace("madde", "").strip()
            k = canonical_key_simple(pfx, mp.group(2))
            rest = _strip_leading_ger_sep(mp.group(3))
            cur_k = k
            out[cur_k] = [rest] if rest else []
            continue
        if cur_k:
            out[cur_k].append(s)
    return {k: _strip_leading_ger_sep(reflow_paragraphs("\n".join(v))) for k, v in out.items() if "".join(v).strip()}


def parse_madde_gerekceleri_section(section_text: str) -> dict[str, str]:
    """Standart 'Madde 1- ...', 'Madde 1 (Başlık)...', 'Geçici Madde 1-' bloklarını ayrıştırır."""
    out: dict[str, list[str]] = {}
    cur_k: str | None = None
    last_num = 0
    seen_started = False
    for ln in section_text.split("\n"):
        s = ln.strip()
        if not s:
            if cur_k and out[cur_k] and out[cur_k][-1] != "":
                out[cur_k].append("")
            continue
        if seen_started and _SECTION_END_RE.match(s):
            # Muhalefet şerhi / Hükümet metni / Komisyon metni başladı -> bitir
            if re.search(r"H[ÜU]K[ÜU]MET[İI]N|KOM[İI]SYON(?:UNUN|UN)?\s+KABUL|MUHALEFET|KARŞI\s+OY", s, re.I):
                break
            if re.search(r"RAPORU\s*$", s, re.I) and cur_k and len(out) >= 3:
                break

        # Ek/Geçici/Mükerrer madde başlığı
        me = _EK_GECICI_GER_HEAD_RE.match(s)
        if me:
            pfx, num_s, paren_t, rest = me.group(1), me.group(2), (me.group(3) or "").strip(), _strip_leading_ger_sep(me.group(4))
            has_sep = bool(re.match(r"^(?:GE[ÇC][İI]C[İI]|EK|M[ÜU]KERRER)\s+M[AN][DB]{2}[EC]\s*\d+(?:/[a-zçğıöşü]+)?\s*(?:[-–—.:]|\([^)]+\)|\s*$)", s, re.I))
            if has_sep:
                k = canonical_key_simple(pfx, num_s)
                cur_k = k
                seen_started = True
                hdr = f"({paren_t})\n" if paren_t else ""
                out[cur_k] = [hdr + rest] if (hdr or rest) else []
                continue

        # Normal madde başlığı
        mm = _TASARI_ALT_HEAD_RE.match(s)
        if mm:
            num_s = mm.group(1)
            paren_t = (mm.group(2) or "").strip()
            rest = _strip_leading_ger_sep(mm.group(3))
            base_num_m = re.match(r"^(\d+)", num_s)
            base_num = int(base_num_m.group(1)) if base_num_m else 0
            # Gerçek madde başlığı kontrolü (cümle içi "Madde 15 uyarınca" veya "Madde 3 metinden" elenir)
            is_head = bool(re.match(
                r"^M[AN][DB]{2}[EC]\s*\d+(?:/[a-zçğıöşü]+)?\s*(?:[-–—.:]+|\([^)]{1,120}\)|\s*$)",
                s, re.I,
            ))
            if is_head and (1 <= base_num <= 2500):
                k = canonical_key_simple("", num_s)
                if k in out and cur_k == k:
                    if rest:
                        out[cur_k].append(rest)
                    continue
                if cur_k is not None and k in out and len(out[k]) > 1 and base_num < last_num - 20:
                    out[cur_k].append(s)
                    continue
                if last_num == 0 or (last_num - 5 <= base_num <= last_num + 150) or "/" in num_s:
                    cur_k = k
                    seen_started = True
                    if "/" not in num_s:
                        last_num = max(last_num, base_num)
                    hdr = f"({paren_t})\n" if paren_t else ""
                    out[cur_k] = [hdr + rest] if (hdr or rest) else []
                    continue

        if cur_k:
            out[cur_k].append(s)

    cleaned: dict[str, str] = {}
    for k, lines in out.items():
        txt = _strip_leading_ger_sep(reflow_paragraphs("\n".join(lines)))
        if len(txt) >= 15:
            cleaned[k] = txt
    return cleaned


def _is_real_gerekce_dict(arts: dict[str, str], strict: bool = False) -> bool:
    """Ayrıştırılan madde bloklarının kanun metni değil gerçek gerekçe olduğunu doğrular."""
    if not arts:
        return False
    sample = list(arts.values())[:20]
    n = len(sample)
    stat_paren = sum(1 for v in sample if re.match(r"^\s*\(1\)\s+", v))
    if stat_paren >= max(2, int(n * 0.4)):
        return False
    # Kanun metninde tipik "Bu Kanunun amacı ... düzenlemektir." veya "Tüzel kişilik ..." kalıpları yerine gerekçe fiilleri aranır
    strong_ger_re = re.compile(
        r"(?i)\b(?:gerekçe|karşılamakta|karşılar|düzenlenmekte|düzenlenmiştir|amaçlanmakta|"
        r"öngörülmekte|getirilmekte|getirilmiştir|esas\s+alınmış|esinlenil|tasarı(?:nın|da)|"
        r"yürürlükteki\s+kanun|eski\s+kanun|sayılı\s+kanunun\s+\d+\s+\w+\s+maddesini|"
        r"hükme\s+bağlanmakta|açıklanmakta|hedeflenmekte|amaçlanmıştır|maddeyle|madde\s+ile|"
        r"maddede\s+|maddenin\s+(?:birinci|ikinci|üçüncü|son|\(\d+\))|komisyonumuzca|"
        r"tadil\s+edilmiş|benimsenmiş|aynen\s+muhafaza|değişiklik\s+yapılmış)\b"
    )
    ger_hits = sum(1 for v in sample if strong_ger_re.search(v))
    if strict:
        return ger_hits >= max(3, int(n * 0.55))
    return ger_hits >= max(1, int(n * 0.25))


def extract_all_gerekce_candidates(text: str) -> tuple[str, dict[str, str], str]:
    """(genel_gerekce, madde_gerekceleri, kaynak_turu) döndürür.
     kaynak_turu: 'komisyon_gerekcesi' (zaten kabul edilen madde nosu) veya 'tasari_gerekcesi'.
    """
    genel = extract_genel_gerekce(text)

    # 1. Öncelik: Komisyonun kabul ettiği maddelerin gerekçeleri (5237 TCK tarzı)
    km_pos = _find_first(_KOM_GER_START_RE, text)
    if km_pos >= 0:
        sub = text[km_pos:]
        if re.search(r"(?im)^\s*GEREK[ÇC]E\s*\(\s*MADDE\s+1\s*\)", sub[:10000]):
            arts = parse_gerekce_paren_section(sub)
            if len(arts) >= 5:
                return genel, arts, "komisyon_gerekcesi"
        line_end = sub.find("\n")
        arts = parse_madde_gerekceleri_section(sub[line_end + 1 if line_end >= 0 else 0:])
        if len(arts) >= 5 and _is_real_gerekce_dict(arts, strict=False):
            return genel, arts, "komisyon_gerekcesi"

    gp = re.search(r"(?im)^\s*GEREK[ÇC]E\s*\(\s*MADDE\s+1\s*\)\s*:", text)
    if gp:
        arts = parse_gerekce_paren_section(text[gp.start():])
        if len(arts) >= 5:
            return genel, arts, "komisyon_gerekcesi"

    # 2. Öncelik: Hükümet Tasarısı MADDE GEREKÇELERİ (birden çok eşleşme varsa en çok madde çıkanı seç)
    best_arts: dict[str, str] = {}
    for mg in _MADDE_GER_START_RE.finditer(text):
        line_end = text.find("\n", mg.start())
        sub = text[line_end + 1 if line_end >= 0 else mg.start():]
        cand = parse_madde_gerekceleri_section(sub)
        if _is_real_gerekce_dict(cand, strict=False) and len(cand) > len(best_arts):
            best_arts = cand
    if len(best_arts) >= 3:
        return genel, best_arts, "tasari_gerekcesi"

    # 3. Yedek: Başlık bulunamadıysa yalnızca gerçek gerekçe dili taşıyan blokları kabul et (kanun metnini ASLA alma!)
    for m_first in list(re.finditer(r"(?im)^\s*M[AN][DB]{2}[EC]\s*1\s*[-–—.:]\s*\S", text))[:8]:
        cand = parse_madde_gerekceleri_section(text[m_first.start():])
        if len(cand) >= 5 and _is_real_gerekce_dict(cand, strict=True) and len(cand) > len(best_arts):
            best_arts = cand
    if len(best_arts) >= 5:
        return genel, best_arts, "tasari_gerekcesi"

    return genel, {}, "yok"


# ---- Tasarı Metni & Komisyon Raporu Teselsül Motoru ----
def extract_commission_report_text(text: str) -> str:
    pos = _find_first(_KOM_RAPOR_RE, text)
    if pos < 0:
        return ""
    line_end = text.find("\n", pos)
    start = line_end + 1 if line_end >= 0 else pos
    stops = []
    for pat in (_HUKUMET_METIN_RE, _KOM_METIN_RE, _KOM_GER_START_RE):
        sp = _find_first(pat, text, start + 200)
        if sp > start:
            stops.append(sp)
    end = min(stops) if stops else min(len(text), start + 350_000)
    return text[start:end]


def _parse_single_draft_block(chunk: str) -> dict[str, dict[str, str]]:
    head_re = re.compile(
        r"^(?:((?:GE[ÇC][İI]C[İI]|EK|M[ÜU]KERRER)\s+)?M[AN][DB]{2}[EC])\s*(\d+(?:/[a-zçğıöşü]+)?)\s*[-–—.:]\s*(.*)$",
        re.I,
    )
    out: dict[str, dict[str, Any]] = {}
    cur_k: str | None = None
    pending_line = ""
    for ln in chunk.split("\n"):
        s = ln.strip()
        if not s:
            continue
        m = head_re.match(s)
        if m:
            pfx, num, rest = m.group(1) or "", m.group(2), m.group(3).strip()
            k = canonical_key_simple(pfx, num)
            if k not in out:
                out[k] = {"title": pending_line, "lines": [rest] if rest else []}
            cur_k = k
            pending_line = ""
            continue
        if pending_line and cur_k:
            out[cur_k]["lines"].append(pending_line)
            pending_line = ""
        if len(s) < 85 and not re.search(r"[.;:,!?]\s*$", s) and not re.match(r"^\(?[0-9a-zçğıöşü]+[.)]\s+", s):
            if not re.match(r"^(?:BİRİNCİ|İKİNCİ|ÜÇÜNCÜ|DÖRDÜNCÜ|BEŞİNCİ|ALTINCI|YEDİNCİ|SEKİZİNCİ|DOKUZUNCU|ONUNCU)\s+(?:KİTAP|KISIM|BÖLÜM|AYIRIM)\b", s, re.I):
                pending_line = s
                continue
        if cur_k:
            out[cur_k]["lines"].append(s)
    if pending_line and cur_k:
        out[cur_k]["lines"].append(pending_line)
    return {k: {"title": v["title"], "text": " ".join(v["lines"])[:4000]} for k, v in out.items()}


def extract_draft_law_articles(text: str, marker_re: re.Pattern[str]) -> dict[str, dict[str, str]]:
    """Birden çok tasarı içeren birleşik raporlarda (örn. 5271 CMK) en geniş madde bloğunu seçer."""
    best: dict[str, dict[str, str]] = {}
    for m in marker_re.finditer(text):
        line_end = text.find("\n", m.start())
        start = line_end + 1 if line_end >= 0 else m.start()
        stops = []
        for pat in (_HUKUMET_METIN_RE, _KOM_METIN_RE, _KOM_GER_START_RE):
            sp = _find_first(pat, text, start + 400)
            if sp > start:
                stops.append(sp)
        end = min(stops) if stops else len(text)
        cand = _parse_single_draft_block(text[start:end])
        if len(cand) > len(best):
            best = cand
    return best


def parse_teselsul_from_report(report_text: str) -> tuple[dict[str, str], set[str], dict[str, str]]:
    """Komisyon raporundan:
      - tasari_to_kanun: {'243': '231', ...}
      - removed_tasari: {'126', ...}
      - komisyon_notes: {'243': 'Tasarının 243 üncü maddesine yapılan ilave...', ...} (tasari anahtarı ile)
    """
    if not report_text:
        return {}, set(), {}
    # Cümle bazlı normalize et
    flat = re.sub(r"\s+", " ", report_text)
    t2k: dict[str, str] = {}
    removed: set[str] = set()
    notes: dict[str, str] = {}

    sentences = re.split(r"(?<=[.])\s+(?=[A-ZÇĞİÖŞÜ])", flat)
    for sent in sentences:
        if "Tasarının" not in sent and "tasarının" not in sent:
            continue
        s = sent.strip()
        if len(s) > 1200:
            s = s[:1200].rsplit(" ", 1)[0] + "…"

        # Aralık eşleşmesi: "Tasarının 120 ilâ 125 inci maddeleri ... 110 ilâ 115 inci maddeler olarak"
        mr = re.search(
            r"Tasarının\s+(\d+)\s+il[âa]\s+(\d+)\s+\w+\s+maddeleri[^.]{0,180}?\b(\d+)\s+il[âa]\s+(\d+)\s+\w+\s+madde(?:ler)?\s+olarak",
            s, re.I,
        )
        if mr:
            t1, t2, k1, k2 = map(int, mr.groups())
            if 0 <= (t2 - t1) == (k2 - k1) <= 100:
                for offset in range(t2 - t1 + 1):
                    tk, kk = str(t1 + offset), str(k1 + offset)
                    t2k[tk] = kk
                    notes.setdefault(tk, s)
                continue

        # Birleştirme: "Tasarının 10 uncu ve 11 inci maddeleri ... birleştiril ... 10 uncu madde olarak"
        mm = re.search(
            r"Tasarının\s+(\d+)\s+\w+\s+ve\s+(\d+)\s+\w+\s+maddeleri[^.]{0,200}?\b(\d+)\s+\w+\s+madde\s+olarak",
            s, re.I,
        )
        if mm:
            t1, t2, kk = mm.group(1), mm.group(2), mm.group(3)
            t2k[t1] = kk
            removed.add(t2)
            notes[t1] = s
            continue

        # Metinden çıkarılma: "Tasarının 126 ncı maddesi ... metinden çıkarılmıştır"
        md = re.search(
            r"Tasarının\s+(\d+)\s+\w+\s+maddesi\b[^.]{0,260}?metinden\s+çıkar",
            s, re.I,
        )
        if md and "olarak kabul" not in s.lower():
            removed.add(md.group(1))
            notes[md.group(1)] = s
            continue

        # Çoklu tek cümle: "Tasarının 21 inci maddesi 20 nci, 22 nci maddesi 21 inci madde olarak..."
        multi = re.findall(r"(?:Tasarının\s+)?(\d+)\s+\w+\s+maddesi(?:\s*,|\s+ise)?\s+(\d+)\s+\w+(?:\s+madde\s+olarak)?", s, re.I)
        if len(multi) >= 2 and "madde olarak" in s.lower():
            for t_n, k_n in multi:
                if t_n.isdigit() and k_n.isdigit():
                    t2k[t_n] = k_n
                    notes.setdefault(t_n, s)
            continue

        # Tekli eşleşme: "Tasarının 243 üncü maddesine yapılan ilave ... ve 231 inci madde olarak kabul edilmiştir."
        ms = re.search(
            r"Tasarının\s+(geçici\s+|ek\s+)?(\d+)\s+\w+\s+maddes\w*\b([^.]{0,550}?)\b(geçici\s+|ek\s+)?(\d+)\s+\w+\s+madde\s+olarak\s+(?:aynen\s+)?kabul",
            s, re.I,
        )
        if ms:
            tpfx, tnum, mid, kpfx, knum = ms.group(1) or "", ms.group(2), ms.group(3), ms.group(4) or "", ms.group(5)
            tk = canonical_key_simple(tpfx, tnum)
            kk = canonical_key_simple(kpfx, knum)
            # "Tasarının X maddesinde yapılan ... 5237 sayılı ... olarak" gibi yanlış sayıları koru
            if "sayılı" not in mid[-15:].lower() and int(knum) <= 2000:
                t2k[tk] = kk
                if len(s) <= 600 and "aynen kabul edilmiştir" not in s.lower():
                    notes[tk] = s
                continue

        # Aynen kabul / redaksiyon notu (numara değişmemişse)
        ma = re.search(r"Tasarının\s+(geçici\s+|ek\s+)?(\d+)\s+\w+\s+maddes\w*\b([^.]{0,450}?)\s+kabul\s+edilmiştir", s, re.I)
        if ma:
            tpfx, tnum = ma.group(1) or "", ma.group(2)
            tk = canonical_key_simple(tpfx, tnum)
            if "aynen kabul" in s.lower() and tk not in t2k:
                t2k[tk] = tk
            elif len(s) <= 600:
                notes.setdefault(tk, s)

    return t2k, removed, notes


def extract_commission_added_articles(report_text: str) -> dict[str, str]:
    """Komisyon raporunda 'yeni 113 üncü madde ilave edilmiştir' şeklinde eklenen maddelerin gerekçesini çıkarır."""
    if not report_text:
        return {}
    out: dict[str, str] = {}
    paras = [p.strip() for p in re.split(r"\n{2,}", report_text) if p.strip()]
    add_re = re.compile(
        r"yeni\s+(\d+)\s+(?:inci|ıncı|üncü|uncu|nci|ncı|ncü|ncu)\s+madde\s+(?:ilave\s+edilmiş|eklenmiş)",
        re.I,
    )
    stop_re = re.compile(
        r"^(?:Tasarının\s+\d+|Komisyonumuzca|Alt\s+Komisyon|BİRİNCİ|İKİNCİ|ÜÇÜNCÜ|DÖRDÜNCÜ|"
        r"(?:Madde\s+\d+)|(?:[A-ZÇĞİÖŞÜ][A-ZÇĞİÖŞÜ\s]{6,})$)"
    )
    i = 0
    while i < len(paras):
        p_flat = re.sub(r"\s+", " ", paras[i])
        m = add_re.search(p_flat)
        if m:
            k_no = m.group(1)
            # Önceki maddenin bitiş cümlesini kes: yeni maddeyi tanıtan cümleden başla
            sent_start = p_flat.rfind(". ", 0, m.start())
            if sent_start >= 0:
                lead = p_flat[sent_start + 2:].strip()
            else:
                lead = p_flat
            body_parts = [lead]
            j = i + 1
            while j < len(paras) and j <= i + 6:
                np_flat = re.sub(r"\s+", " ", paras[j])
                if add_re.search(np_flat) or stop_re.match(np_flat):
                    break
                if len(np_flat) >= 25:
                    body_parts.append(np_flat)
                if np_flat.endswith(("”", "\"", ".”", ".\"", "kabul edilmiştir.")):
                    j += 1
                    break
                j += 1
            joined = "\n\n".join(body_parts).strip()
            if len(joined) >= 60 and k_no not in out:
                out[k_no] = joined
            i = j
            continue
        i += 1
    return out


def extract_commission_rewritten_notes(report_text: str) -> dict[str, str]:
    """Komisyon raporunda 'X inci madde olarak kabul edilmiştir' şeklinde yeniden düzenlenen maddelerin açıklamasını çıkarır."""
    if not report_text:
        return {}
    out: dict[str, str] = {}
    flat = re.sub(r"\s+", " ", report_text)
    pat = re.compile(r"\b(\d+)\s+(?:inci|ıncı|üncü|uncu|nci|ncı|ncü|ncu)\s+madde\s+olarak\s+(?:kabul\s+edilmiştir|yeniden\s+düzenlenmiştir)", re.I)
    for m in pat.finditer(flat):
        k_no = m.group(1)
        if k_no in out:
            continue
        # Paragrafın / cümlenin başlangıcını bul (en fazla 1500 karakter geriye)
        win_start = max(0, m.start() - 1200)
        # Son "kabul edilmiştir." veya "çıkarılmıştır." cümlesinden sonra başla
        prev_end = max(
            flat.rfind("kabul edilmiştir. ", win_start, m.start()),
            flat.rfind("çıkarılmıştır. ", win_start, m.start()),
            flat.rfind("muhafaza edilmiştir. ", win_start, m.start()),
        )
        if prev_end >= 0:
            s_idx = flat.find(". ", prev_end) + 2
        else:
            s_idx = flat.rfind(". ", win_start, m.start())
            s_idx = s_idx + 2 if s_idx >= 0 else win_start
        txt = flat[s_idx:m.end()].strip()
        if len(txt) >= 120 and "aynen kabul edilmiştir" not in txt.lower():
            out[k_no] = txt
    return out


def align_articles_by_content(
    source_arts: dict[str, dict[str, str]],
    target_arts: dict[str, dict[str, str]],
    seed_map: dict[str, str],
    removed: set[str],
) -> dict[str, str]:
    """Hükümet Tasarısı maddeleri ile Kabul Edilen Kanun maddelerini metin/başlık
    benzerliği ve monoton sıra korumasıyla eşleştirir."""
    if not source_arts or not target_arts:
        return dict(seed_map)

    def sort_key(k: str) -> tuple[int, int, str]:
        m = re.match(r"^(gecici|ek|mukerrer)?(\d+)(.*)$", k)
        if not m:
            return (9, 99999, k)
        grp = {"": 0, "ek": 1, "gecici": 2, "mukerrer": 3}.get(m.group(1) or "", 4)
        return (grp, int(m.group(2)), m.group(3))

    src_keys = [k for k in sorted(source_arts.keys(), key=sort_key) if k not in removed and source_arts[k].get("text")]
    tgt_keys = sorted(target_arts.keys(), key=sort_key)
    if not src_keys or not tgt_keys:
        return dict(seed_map)

    src_toks = {k: tokenize_sig(source_arts[k].get("title", "") + " " + source_arts[k].get("text", "")) for k in src_keys}
    tgt_toks = {k: tokenize_sig(target_arts[k].get("title", "") + " " + target_arts[k].get("text", "")) for k in tgt_keys}
    tgt_idx = {k: i for i, k in enumerate(tgt_keys)}

    # Önce seed_map'ten yalnızca target_arts içinde var olanları doğrula
    out: dict[str, str] = {}
    used_tgt: set[str] = set()
    for sk, tk in seed_map.items():
        if sk in removed or tk not in target_arts:
            continue
        if sk in src_toks and tk in tgt_toks:
            sim = dice_similarity(src_toks[sk], tgt_toks[tk])
            if sim >= 0.20 or len(src_toks[sk]) < 4 or len(tgt_toks[tk]) < 4:
                out[sk] = tk
                used_tgt.add(tk)
        else:
            out[sk] = tk
            used_tgt.add(tk)

    # Kalanları monoton pencere içinde (bulamazsa tam kanun taramasıyla) en iyi Dice benzerliğiyle eşleştir
    last_tgt_i = -1
    for sk in src_keys:
        if sk in out:
            last_tgt_i = max(last_tgt_i, tgt_idx.get(out[sk], last_tgt_i))
            continue
        s_grp = re.match(r"^(gecici|ek|mukerrer)?", sk).group(1) or ""
        st = src_toks[sk]
        if len(st) < 3:
            continue
        s_title = ascii_fold(source_arts[sk].get("title", ""))

        def _best_in_range(lo: int, hi: int, use_proximity: bool) -> tuple[str | None, float]:
            btk = None
            bsc = 0.0
            for idx in range(lo, hi):
                tk = tgt_keys[idx]
                if tk in used_tgt:
                    continue
                t_grp = re.match(r"^(gecici|ek|mukerrer)?", tk).group(1) or ""
                if t_grp != s_grp:
                    continue
                sim = dice_similarity(st, tgt_toks[tk])
                t_title = ascii_fold(target_arts[tk].get("title", ""))
                if s_title and t_title and (s_title == t_title or title_overlap_score(s_title, t_title) >= 0.8):
                    sim += 0.18
                if use_proximity and idx == last_tgt_i + 1:
                    sim += 0.03
                if sim > bsc:
                    bsc = sim
                    btk = tk
            return btk, bsc

        lo = max(0, last_tgt_i - 4) if s_grp == "" else 0
        hi = min(len(tgt_keys), max(last_tgt_i, 0) + 65) if s_grp == "" else len(tgt_keys)
        best_tk, best_sc = _best_in_range(lo, hi, True)
        if best_tk and best_sc >= 0.46:
            out[sk] = best_tk
            used_tgt.add(best_tk)
            last_tgt_i = max(last_tgt_i, tgt_idx[best_tk])
        elif s_grp == "":
            # Bölüm atlamış maddeler için (örn. CMK tutuklama) tam kanunda yüksek eşikle ara
            g_tk, g_sc = _best_in_range(0, len(tgt_keys), False)
            if g_tk and g_sc >= 0.56:
                out[sk] = g_tk
                used_tgt.add(g_tk)

    return out


# ---- TBMM İstemcisi (Disk Önbellekli) ----
class GerekceFetcher:
    def __init__(self, cache_dir: Path, delay: float = 0.25, timeout: int = 40):
        self.cache_dir = cache_dir
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        self.delay = max(0.0, delay)
        self.timeout = timeout
        self._last = 0.0
        self.s = requests.Session()
        self.s.headers["User-Agent"] = BROWSER_UA

    def _pace(self) -> None:
        dt = time.monotonic() - self._last
        if dt < self.delay:
            time.sleep(self.delay - dt)
        self._last = time.monotonic()

    def _file_cache(self, url: str, suffix: str = "") -> Path:
        h = hashlib.sha1(url.encode("utf-8")).hexdigest()[:16]
        ext = suffix or Path(url.split("?")[0]).suffix or ".bin"
        p = self.cache_dir / f"{h}{ext}"
        return p

    def get_bytes(self, url: str, max_bytes: int = 55_000_000) -> bytes | None:
        p = self._file_cache(url)
        if p.exists() and p.stat().st_size > 200:
            return p.read_bytes()
        self._pace()
        try:
            r = self.s.get(url, timeout=self.timeout, stream=True)
            if r.status_code != 200:
                return None
            chunks = []
            total = 0
            for ch in r.iter_content(65536):
                total += len(ch)
                if total > max_bytes:
                    return None
                chunks.append(ch)
            data = b"".join(chunks)
            if len(data) < 200:
                return None
            p.write_bytes(data)
            return data
        except requests.RequestException:
            return None

    def get_text(self, url: str) -> str | None:
        b = self.get_bytes(url, max_bytes=10_000_000)
        if not b:
            return None
        return b.decode("utf-8", errors="replace")

    def find_modern_report_urls(self, guid: str) -> dict[str, Any]:
        """KanunTeklifi/<guid> sayfasından Komisyon Raporu CDN URL'lerini ve dönem/sıra sayısını döndürür."""
        teklif_url = f"{TBMM_BASE}/Yasama/KanunTeklifi/{guid.lower()}"
        p = self._file_cache(teklif_url, ".meta.json")
        if p.exists():
            try:
                return json.loads(p.read_text(encoding="utf-8"))
            except Exception:
                pass
        info: dict[str, Any] = {"teklif_url": teklif_url, "urls": [], "donem": "", "sira_sayisi": ""}
        page = self.get_text(teklif_url)
        if not page:
            return info
        # Sıra sayısı / dönem bilgisi
        m_ss = re.search(r"S[ıi]ra\s+Say[ıi]s[ıi]\s*(?:</[^>]+>\s*<[^>]+>|\s*[:\-])\s*(\d+)", page, re.I)
        if m_ss:
            info["sira_sayisi"] = m_ss.group(1)
        m_dn = re.search(r"D[öo]nem\s*(?:</[^>]+>\s*<[^>]+>|\s*[:\-])\s*(\d+)", page, re.I)
        if m_dn:
            info["donem"] = m_dn.group(1)

        urls = list(dict.fromkeys(re.findall(
            r"https?://cdn\.tbmm\.gov\.tr/KKBSPublicFile/[^\s\"'<>]+DosyaKomisyonRaporunuVerdi/[^\s\"'<>]+",
            page,
        )))
        # URL'den dönem çıkar
        if urls and not info["donem"]:
            md = re.search(r"/D(\d+)/", urls[0])
            if md:
                info["donem"] = md.group(1)

        # Doğrudan CDN linki yoksa komisyon-raporlari-oto-arama API'sini dene (4857 İşK vb.)
        if not urls:
            m_oto = re.search(
                r"/Yasama/komisyon-raporlari-oto-arama\?siraSayi=(\d+)&(?:amp;)?ortakDonemId=([0-9a-fA-F\-]+)",
                page,
            )
            if m_oto:
                ss_no, ortak_id = m_oto.group(1), m_oto.group(2)
                info["sira_sayisi"] = info["sira_sayisi"] or ss_no
                self._pace()
                try:
                    jr = self.s.get(
                        f"{TBMM_BASE}/Yasama/KomisyonRaporlari-Sonuc-Sayfa",
                        params={
                            "draw": 1, "start": 0, "length": 10,
                            "SiraSayisiNumarasi": ss_no,
                            "OrtakDonemId": ortak_id,
                        },
                        timeout=self.timeout,
                    )
                    if jr.status_code == 200:
                        for row in jr.json().get("data") or []:
                            if not info["donem"] and row.get("yasamaDonemi"):
                                info["donem"] = str(row["yasamaDonemi"])
                            for val in row.values():
                                if isinstance(val, str) and "DosyaKomisyonRaporunuVerdi" in val:
                                    for u in re.findall(r"https?://cdn\.tbmm\.gov\.tr/[^\s\"'<>\\]+", val):
                                        if u not in urls:
                                            urls.append(u)
                except (requests.RequestException, ValueError):
                    pass

        info["urls"] = urls
        p.write_text(json.dumps(info, ensure_ascii=False), encoding="utf-8")
        return info

    def find_www5_sirasayi_urls(self, law_no: str, law_title: str, target_year: int | None) -> list[dict[str, str]]:
        """www5 kanunlar_erisim.sorgula ile ilgili kanunun Sıra Sayısı PDF linklerini döndürür."""
        ck = f"www5_{law_no}_{target_year or 'any'}"
        p = self._file_cache(ck, ".www5.json")
        if p.exists():
            try:
                return json.loads(p.read_text(encoding="utf-8"))
            except Exception:
                pass
        self._pace()
        try:
            r = self.s.post(
                f"{TBMM5_BASE}/develop/owa/kanunlar_erisim.sorgula",
                data={"pkanunno": str(law_no), "pkelime": "", "q": "2"},
                timeout=self.timeout,
            )
            if r.status_code != 200:
                return []
            r.encoding = "windows-1254"
            html_s = r.text
        except requests.RequestException:
            return []

        soup = BeautifulSoup(html_s, "html.parser")
        candidates: list[tuple[float, dict[str, str]]] = []
        # Her kanun bloğu/satırı içinde ss*.pdf ara
        for tr in soup.find_all("tr"):
            tr_txt = clean_ws(tr.get_text(" "))
            if not tr_txt or len(tr_txt) < 10:
                continue
            ss_links = []
            for a in tr.find_all("a", href=True):
                href = a["href"].strip()
                if re.search(r"ss\d+(?:ek\d+)?\.pdf$", href, re.I):
                    if href.startswith("http://"):
                        href = "https://" + href[7:]
                    elif href.startswith("/"):
                        href = TBMM5_BASE + href
                    ss_links.append(href)
            if not ss_links:
                continue
            # Yıl ve başlık skoru hesapla
            score = title_overlap_score(law_title, tr_txt)
            years = [int(y) for y in re.findall(r"\b(19\d{2}|20\d{2})\b", tr_txt)]
            if target_year and years:
                if any(abs(y - target_year) <= 1 for y in years):
                    score += 2.0
                elif all(abs(y - target_year) > 3 for y in years):
                    score -= 1.5
            # En alakalı ss linklerini ekle
            for href in dict.fromkeys(ss_links):
                m_ss = re.search(r"/(?:tbmm|mm__|dm__|mgk_|cs__)(\d{2})[^/]*ss0*(\d+)(ek\d+)?\.pdf$", href, re.I)
                donem = str(int(m_ss.group(1))) if m_ss else ""
                ss_no = m_ss.group(2) if m_ss else ""
                ek = m_ss.group(3) or "" if m_ss else ""
                candidates.append((score, {"url": href, "donem": donem, "sira_sayisi": ss_no + (f" ({ek})" if ek else ""), "score": f"{score:.2f}"}))

        # Eğer tr yapısı iç içeyse tüm sayfadan regex ile eşleştir
        if not candidates:
            all_links = re.findall(r"https?://www5\.tbmm\.gov\.tr/tutanaklar/[^\s\"'<>]*ss\d+(?:ek\d+)?\.pdf", html_s, re.I)
            for href in dict.fromkeys(all_links):
                href = "https://" + href[7:] if href.startswith("http://") else href
                m_ss = re.search(r"/(?:tbmm|mm__|dm__|mgk_|cs__)(\d{2})[^/]*ss0*(\d+)(ek\d+)?\.pdf$", href, re.I)
                donem = str(int(m_ss.group(1))) if m_ss else ""
                ss_no = m_ss.group(2) if m_ss else ""
                candidates.append((0.1, {"url": href, "donem": donem, "sira_sayisi": ss_no, "score": "0.10"}))

        candidates.sort(key=lambda x: -x[0])
        # Benzersiz URL'leri sıralı koru
        seen: set[str] = set()
        out: list[dict[str, str]] = []
        for sc, item in candidates:
            if item["url"] in seen:
                continue
            # Eğer bariz yanlış dönem ise ele (ör. 1926'daki 743/4721 yerine 2001'deki 4721)
            if target_year and sc < -0.5:
                continue
            seen.add(item["url"])
            out.append(item)
        p.write_text(json.dumps(out[:6], ensure_ascii=False), encoding="utf-8")
        return out[:6]


def build_gerekce_for_law(
    slug: str,
    law_no: str,
    title: str,
    guid: str | None,
    fetcher: GerekceFetcher,
) -> dict[str, Any] | None:
    law_dir = LAWS_DIR / slug
    md_path = law_dir / "metin.md"
    if not md_path.exists():
        return None
    raw_md = md_path.read_text(encoding="utf-8", errors="replace")
    enacted_arts = parse_md_articles_basic(raw_md)
    if not enacted_arts:
        return None

    tarihce_data = None
    tj_path = law_dir / "tarihce.json"
    if tj_path.exists():
        try:
            tarihce_data = json.loads(tj_path.read_text(encoding="utf-8"))
            # İlk metin varsa hizalama referansı olarak kullan (değişmiş maddelerde daha isabetli!)
            for k, mv in (tarihce_data.get("maddeler") or {}).items():
                ilk = (mv.get("ilk") or {}).get("metin")
                if ilk and k in enacted_arts:
                    enacted_arts[k]["ilk_text"] = ilk[:5000]
        except Exception:
            pass

    target_year = extract_enactment_year(raw_md, tarihce_data)
    sources_to_try: list[dict[str, str]] = []
    teklif_url = ""

    if guid:
        mod_info = fetcher.find_modern_report_urls(guid)
        teklif_url = mod_info.get("teklif_url") or ""
        for u in mod_info.get("urls") or []:
            sources_to_try.append({
                "url": u,
                "donem": str(mod_info.get("donem") or ""),
                "sira_sayisi": str(mod_info.get("sira_sayisi") or ""),
                "tur": "tbmm_komisyon_raporu",
            })

    # Fallback: www5 Sıra Sayısı PDF adayları (1999 öncesi veya modern HTML eksikse!)
    www5_added = False
    def ensure_www5() -> None:
        nonlocal www5_added
        if www5_added:
            return
        www5_added = True
        for item in fetcher.find_www5_sirasayi_urls(law_no, title, target_year):
            sources_to_try.append({
                "url": item["url"],
                "donem": item.get("donem", ""),
                "sira_sayisi": item.get("sira_sayisi", ""),
                "tur": "tbmm_sira_sayisi_pdf",
            })

    if not sources_to_try:
        ensure_www5()

    normal_enacted_count = sum(1 for k in enacted_arts if re.match(r"^\d+$", k))
    best_genel = ""
    best_genel_src: dict[str, str] | None = None
    best_result: dict[str, Any] | None = None
    best_art_count = -1

    idx_s = 0
    while idx_s < len(sources_to_try):
        src = sources_to_try[idx_s]
        idx_s += 1
        url = src["url"]
        ext = Path(url.split("?")[0]).suffix.lower()
        data = fetcher.get_bytes(url)
        if not data:
            continue

        is_truncated = False
        if ext in (".htm", ".html"):
            plain, rel_links = html_bytes_to_text(data)
            if rel_links:
                # Örn. 4721 TMK ss723.htm -> ss723m-2.htm devam dosyasına işaret ediyor
                is_truncated = True
        elif ext == ".pdf":
            plain, _ = pdf_bytes_to_text(data)
        else:
            continue

        if len(plain) < 500:
            continue

        genel, raw_maddeler, ger_tur = extract_all_gerekce_candidates(plain)
        if len(genel) > len(best_genel):
            best_genel = genel
            best_genel_src = src

        # Yetersizse www5 tam PDF yedeğini kuyruğa ekle
        if (is_truncated or len(raw_maddeler) < max(3, int(normal_enacted_count * 0.25))) and not www5_added:
            ensure_www5()

        if len(raw_maddeler) < 3 and not genel:
            continue

        # Fix E: Sıra sayısı / dönem HTML veya PDF üst metninden boşsa doldur
        src_ss = str(src.get("sira_sayisi") or "")
        src_donem = str(src.get("donem") or "")
        if not src_ss:
            m_ss_txt = re.search(r"S\.?\s*Sayısı\s*[:\-]?\s*(\d+)", plain[:4000], re.I)
            if m_ss_txt:
                src_ss = m_ss_txt.group(1)
        if not src_donem:
            m_dn_txt = re.search(r"Dönem\s*[:\-]?\s*(\d+)", plain[:4000], re.I)
            if m_dn_txt:
                src_donem = m_dn_txt.group(1)
            elif "/D" in url:
                m_dn_u = re.search(r"/D(\d+)/", url)
                if m_dn_u:
                    src_donem = m_dn_u.group(1)

        # Teselsül eşleştirmesi
        report_txt = extract_commission_report_text(plain)
        t2k_report, removed, kom_notes = parse_teselsul_from_report(report_txt)
        hukumet_arts = extract_draft_law_articles(plain, _HUKUMET_METIN_RE)
        kom_arts = extract_draft_law_articles(plain, _KOM_METIN_RE)

        target_for_align = {
            k: {"title": v.get("title", ""), "text": v.get("ilk_text") or v.get("text", "")}
            for k, v in enacted_arts.items()
        }
        kom_to_enacted: dict[str, str] = {}
        if len(kom_arts) >= max(5, int(normal_enacted_count * 0.5)):
            kom_to_enacted = align_articles_by_content(kom_arts, target_for_align, {}, set())

        maddeler_out: dict[str, dict[str, str]] = {}
        tasari_kaymali = 0
        komisyon_notlu = 0

        if ger_tur == "komisyon_gerekcesi":
            for k, txt in raw_maddeler.items():
                kk = kom_to_enacted.get(k, k) if kom_to_enacted else k
                if kk not in enacted_arts:
                    continue
                rec: dict[str, str] = {"metin": txt, "kaynak": "komisyon_gerekcesi"}
                if kk != k:
                    rec["tasari_madde"] = k
                    tasari_kaymali += 1
                note = kom_notes.get(k, "")
                if note:
                    rec["komisyon_notu"] = note
                    komisyon_notlu += 1
                maddeler_out[kk] = rec
        else:
            # İki aşamalı eşleştirme: Tasarı -> Komisyon Kabul -> Yürürlükteki Kanun (Genel Kurul kaymalarını da yakalar)
            if kom_to_enacted:
                t2k_seed = {t: kom_to_enacted[k] for t, k in t2k_report.items() if k in kom_to_enacted}
                t2e_direct = align_articles_by_content(hukumet_arts, target_for_align, t2k_seed, removed) if hukumet_arts else t2k_seed
                if hukumet_arts:
                    t2kom = align_articles_by_content(hukumet_arts, kom_arts, t2k_report, removed)
                    t2k = dict(t2e_direct)
                    for tk, kmk in t2kom.items():
                        if tk not in t2k and kmk in kom_to_enacted:
                            t2k[tk] = kom_to_enacted[kmk]
                else:
                    t2k = t2k_seed
            elif hukumet_arts:
                t2k = align_articles_by_content(hukumet_arts, target_for_align, t2k_report, removed)
            else:
                t2k = dict(t2k_report)

            shifted_count = sum(1 for a, b in t2k.items() if a != b)
            is_shifted = (len(t2k) >= 5 and shifted_count >= 3) or (len(raw_maddeler) > int(normal_enacted_count * 1.06))
            used_targets = set(t2k.values())

            for tk, txt in raw_maddeler.items():
                if tk in removed:
                    continue
                if tk in t2k:
                    kk = t2k[tk]
                    kaynak_tag = "tasari_eslesme" if kk != tk else "tasari_gerekcesi"
                elif tk in enacted_arts and not is_shifted:
                    kk = tk
                    kaynak_tag = "tasari_gerekcesi"
                elif tk in enacted_arts and is_shifted and tk not in used_targets and tk not in maddeler_out:
                    # Kaymalı kanunlarda körü körüne aynı numaraya atama YAPMA; içerik benzerliğini doğrula
                    sim_ok = dice_similarity(
                        tokenize_sig(txt),
                        tokenize_sig(target_for_align[tk].get("title", "") + " " + target_for_align[tk].get("text", "")),
                    )
                    if sim_ok < 0.24:
                        continue
                    kk = tk
                    kaynak_tag = "tasari_gerekcesi"
                else:
                    continue
                if kk not in enacted_arts:
                    continue
                if kk in maddeler_out and len(maddeler_out[kk]["metin"]) >= len(txt):
                    continue
                rec = {"metin": txt, "kaynak": kaynak_tag}
                if tk != kk:
                    rec["tasari_madde"] = tk
                    tasari_kaymali += 1
                if kom_notes.get(tk):
                    rec["komisyon_notu"] = kom_notes[tk]
                    komisyon_notlu += 1
                maddeler_out[kk] = rec

            # Komisyon tarafından yeni eklenen maddelerin gerekçeleri (örn. HMK m.113 -> Kanun m.107 Belirsiz Alacak!)
            kom_added = extract_commission_added_articles(report_txt)
            for kmk, added_txt in kom_added.items():
                enacted_k = kom_to_enacted.get(kmk, kmk if not is_shifted else "")
                if not enacted_k or enacted_k not in enacted_arts:
                    continue
                if enacted_k not in maddeler_out:
                    rec_add: dict[str, str] = {"metin": added_txt, "kaynak": "komisyon_eklemesi"}
                    if kmk != enacted_k:
                        rec_add["tasari_madde"] = f"Kom.{kmk}"
                    maddeler_out[enacted_k] = rec_add
                    komisyon_notlu += 1

            # Komisyon raporunda yeniden düzenlenerek kabul edilen eksik maddeler (örn. CMK m.100 Tutuklama nedenleri)
            if is_shifted:
                kom_rw = extract_commission_rewritten_notes(report_txt)
                for kmk, rw_txt in kom_rw.items():
                    enacted_k = kom_to_enacted.get(kmk, kmk)
                    if not enacted_k or enacted_k not in enacted_arts or enacted_k in maddeler_out:
                        continue
                    rec_rw: dict[str, str] = {"metin": rw_txt, "kaynak": "komisyon_raporu"}
                    if kmk != enacted_k:
                        rec_rw["tasari_madde"] = f"Kom.{kmk}"
                    maddeler_out[enacted_k] = rec_rw
                    komisyon_notlu += 1

        art_cnt = len(maddeler_out)
        if art_cnt > best_art_count or (art_cnt == best_art_count and len(genel) > len((best_result or {}).get("genel_gerekce", ""))):
            best_art_count = art_cnt
            best_result = {
                "v": SCHEMA_VERSION,
                "law_number": str(law_no),
                "slug": slug,
                "title": title,
                "generated_at": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
                "kaynak": {
                    "tur": src.get("tur", "tbmm_komisyon_raporu"),
                    "donem": src_donem,
                    "sira_sayisi": src_ss,
                    "url": url,
                    "teklif_url": teklif_url,
                    "gerekce_turu": ger_tur,
                },
                "genel_gerekce": genel,
                "ozet": {
                    "genel_var": bool(genel),
                    "genel_karakter": len(genel),
                    "madde_sayisi": art_cnt,
                    "eslesen_oran": round(art_cnt / max(1, normal_enacted_count), 3),
                    "tasari_kaymali": tasari_kaymali,
                    "komisyon_notlu": komisyon_notlu,
                },
                "maddeler": maddeler_out,
            }

        # Yeterince eksiksiz bir sonuç bulunduysa diğer yedek PDF'leri boşuna indirme
        if not is_truncated and art_cnt >= max(10, int(normal_enacted_count * 0.72)) and len(genel) >= 800:
            break

    if not best_result:
        return None
    # Eğer daha uzun bir Genel Gerekçe başka kaynaktan geldiyse (ör. 4721 HTML Genel Gerekçe + PDF maddeler) birleştir
    if len(best_genel) > len(best_result.get("genel_gerekce", "")) + 500:
        best_result["genel_gerekce"] = best_genel
        best_result["ozet"]["genel_var"] = True
        best_result["ozet"]["genel_karakter"] = len(best_genel)
        if best_genel_src and best_genel_src.get("url") != best_result["kaynak"].get("url"):
            best_result["kaynak"]["genel_url"] = best_genel_src["url"]
    return best_result


def save_gerekce_json(slug: str, data: dict[str, Any]) -> str:
    out_path = LAWS_DIR / slug / "gerekce.json"
    blob = json.dumps(data, ensure_ascii=False, separators=(",", ":"))
    out_path.write_text(blob, encoding="utf-8")
    return hashlib.sha256(blob.encode("utf-8")).hexdigest()[:16]


def rebuild_gerekce_index() -> dict[str, Any]:
    laws: dict[str, Any] = {}
    for p in sorted(LAWS_DIR.glob("*/gerekce.json")):
        slug = p.parent.name
        try:
            raw = p.read_bytes()
            data = json.loads(raw.decode("utf-8"))
        except Exception:
            continue
        oz = data.get("ozet") or {}
        ky = data.get("kaynak") or {}
        laws[slug] = {
            "law_number": str(data.get("law_number") or ""),
            "gerekce_sha256": hashlib.sha256(raw).hexdigest()[:16],
            "genel_var": bool(oz.get("genel_var")),
            "madde_sayisi": int(oz.get("madde_sayisi") or 0),
            "eslesen_oran": float(oz.get("eslesen_oran") or 0.0),
            "sira_sayisi": str(ky.get("sira_sayisi") or ""),
            "donem": str(ky.get("donem") or ""),
            "kaynak_url": str(ky.get("url") or ""),
        }
    idx = {
        "v": SCHEMA_VERSION,
        "updated_at": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
        "count": len(laws),
        "laws": laws,
    }
    GEREKCE_INDEX_PATH.write_text(
        json.dumps(idx, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    return idx


def collect_targets(mode: str, laws_filter: list[str] | None, max_laws: int | None) -> list[dict[str, Any]]:
    ti_laws: dict[str, Any] = {}
    if TARIHCE_INDEX_PATH.exists():
        ti_laws = (json.loads(TARIHCE_INDEX_PATH.read_text(encoding="utf-8")).get("laws") or {})

    indeks_docs = json.loads(INDEX_PATH.read_text(encoding="utf-8")).get("documents") or []
    by_slug: dict[str, dict[str, Any]] = {}
    by_no: dict[str, dict[str, Any]] = {}
    for d in indeks_docs:
        p = str(d.get("path") or "")
        if not p:
            continue
        slug = p.replace("kanunlar/", "").rstrip("/")
        if d.get("type") == "MULGA" or MULGA_SLUG_RE.search(slug):
            continue
        if d.get("type") != "KANUN":
            continue
        entry = {
            "slug": slug,
            "law_number": str(d.get("law_number") or ""),
            "title": str(d.get("title") or slug),
            "guid": (ti_laws.get(slug) or {}).get("tbmm_guid"),
        }
        by_slug[slug] = entry
        if entry["law_number"] and entry["law_number"] not in by_no:
            by_no[entry["law_number"]] = entry

    targets: list[dict[str, Any]] = []
    if laws_filter:
        for tok in laws_filter:
            tok = tok.strip()
            if tok in by_slug:
                targets.append(by_slug[tok])
            elif tok in by_no:
                targets.append(by_no[tok])
    elif mode in ("core", "incremental"):
        # Önce tarihce-indeks'teki tüm kanunlar (önemli 56 kanun), ardından ek çekirdek kanunlar
        seen: set[str] = set()
        for slug in sorted(ti_laws.keys(), key=lambda s: (0 if ti_laws[s].get("tbmm_guid") else 1, s)):
            if slug in by_slug and slug not in seen:
                targets.append(by_slug[slug])
                seen.add(slug)
        for no in EXTRA_CORE_LAW_NUMBERS:
            if no in by_no and by_no[no]["slug"] not in seen:
                targets.append(by_no[no])
                seen.add(by_no[no]["slug"])
        if mode == "incremental":
            targets = [t for t in targets if not (LAWS_DIR / t["slug"] / "gerekce.json").exists()]
    else:
        targets = sorted(by_slug.values(), key=lambda x: x["slug"])

    if max_laws is not None and max_laws > 0:
        targets = targets[:max_laws]
    return targets


def main() -> int:
    ap = argparse.ArgumentParser(description="TBMM Kanun Gerekçeleri üreticisi")
    ap.add_argument("--laws", help="Virgülle ayrılmış kanun no veya slug listesi (ör: 5237,5271)")
    ap.add_argument("--mode", choices=("core", "incremental", "all"), default="core")
    ap.add_argument("--max-laws", type=int, default=0)
    ap.add_argument("--delay", type=float, default=0.25)
    ap.add_argument("--cache-dir", default="/tmp/acik-mevzuat-gerekce-cache")
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--index-only", action="store_true")
    args = ap.parse_args()

    if args.index_only:
        idx = rebuild_gerekce_index()
        print(f"gerekce-indeks.json yenilendi: {idx['count']} kanun")
        return 0

    laws_filter = [x for x in args.laws.split(",") if x.strip()] if args.laws else None
    targets = collect_targets(args.mode, laws_filter, args.max_laws or None)
    fetcher = GerekceFetcher(Path(args.cache_dir), delay=args.delay)

    print(f"Toplam hedef kanun: {len(targets)}")
    ok = 0
    skipped = 0
    missed = 0
    for i, t in enumerate(targets, 1):
        slug = t["slug"]
        out_p = LAWS_DIR / slug / "gerekce.json"
        if out_p.exists() and not args.force and not laws_filter:
            skipped += 1
            continue
        t0 = time.monotonic()
        try:
            res = build_gerekce_for_law(slug, t["law_number"], t["title"], t.get("guid"), fetcher)
        except Exception as ex:
            print(f"[{i}/{len(targets)}] HATA {slug}: {ex}")
            missed += 1
            continue
        dt = time.monotonic() - t0
        if not res:
            print(f"[{i}/{len(targets)}] YOK  {slug} ({dt:.1f}s)")
            missed += 1
            continue
        save_gerekce_json(slug, res)
        oz = res["ozet"]
        ky = res["kaynak"]
        kb = out_p.stat().st_size / 1024
        print(
            f"[{i}/{len(targets)}] OK   {t['law_number']:>4} {slug[:38]:<38} "
            f"genel={len(res['genel_gerekce']):>6}c  madde={oz['madde_sayisi']:>4} "
            f"({oz['eslesen_oran']*100:4.0f}%) kayma={oz['tasari_kaymali']:>3} "
            f"ss={ky.get('sira_sayisi','?'):<4} {kb:6.0f}KB ({dt:.1f}s)"
        )
        ok += 1

    idx = rebuild_gerekce_index()
    print(f"\nTamamlandı: ok={ok}, atlanan={skipped}, bulunamayan={missed}, indeks toplam={idx['count']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
