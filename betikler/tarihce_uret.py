#!/usr/bin/env python3
"""TBMM (www.tbmm.gov.tr / cdn.tbmm.gov.tr / www5.tbmm.gov.tr) ve
Anayasa Mahkemesi Norm Denetimi Kararlar Bilgi Bankası açık API'si üzerinden
kanunların tarihsel metinlerini ve AYM iptal öncesi metinlerini üretir.

Güvenlik ve kapsam:
- Yalnızca herkese açık, CAPTCHA gerektirmeyen resmî uç noktalar kullanılır:
  * TBMM modern arşiv (1999+): www.tbmm.gov.tr/Yasama/Kanun-Sorgu-Sonuc-Sayfa
    ve cdn.tbmm.gov.tr/KKBSPublicFile/...
  * TBMM eski arşiv (1920-1999): www5.tbmm.gov.tr/develop/owa/kanunlar_erisim.sorgula
  * AYM KBB arama: kararlarbilgibankasi.anayasa.gov.tr/api/core/public/search
- /api/core/public/download-decision çağrılmaz ve güvenlik başlığı üretilmez.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import io
import json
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

ROOT = Path(__file__).resolve().parents[1]
LAWS_DIR = ROOT / "kanunlar"
INDEX_PATH = ROOT / "indeks.json"
TARIHCE_INDEX_PATH = ROOT / "tarihce-indeks.json"

SCHEMA_VERSION = 1

CORE_LAW_NUMBERS = [
    "5271", "5237", "2709", "4721", "6098", "6100", "6102", "2577", "2004",
    "4857", "657", "5275", "5326", "6502", "6698", "7201", "1136", "213",
    "6216", "2575", "2576", "2559", "5235", "5510", "2918", "2942", "5393",
    "3065", "193", "634", "1512", "5718", "6769", "5846", "4734", "4760",
    "2935", "6085", "5684", "2247", "4483", "3095", "6356", "6750", "2820",
    "2839", "6271", "2443", "6706", "4632", "1475", "5320", "5252", "6101",
    "6103", "4722",
]

TBMM_BASE = "https://www.tbmm.gov.tr"
TBMM5_BASE = "https://www5.tbmm.gov.tr"
AYM_BASE = "https://kararlarbilgibankasi.anayasa.gov.tr"

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0 Safari/537.36"
)

ONEK_MAP = {
    "geçici": "gecici",
    "gecici": "gecici",
    "ek": "ek",
    "mükerrer": "mukerrer",
    "mukerrer": "mukerrer",
    "muvakkat": "gecici",
}

TURKISH_ORDINALS = {
    "birinci": 1, "ikinci": 2, "üçüncü": 3, "ucuncu": 3, "dördüncü": 4, "dorduncu": 4,
    "beşinci": 5, "besinci": 5, "altıncı": 6, "altinci": 6, "yedinci": 7,
    "sekizinci": 8, "dokuzuncu": 9, "onuncu": 10, "onbirinci": 11, "onikinci": 12,
    "onüçüncü": 13, "onucuncu": 13, "ondördüncü": 14, "ondorduncu": 14,
    "onbeşinci": 15, "onbesinci": 15, "onaltıncı": 16, "onaltinci": 16,
    "onyedinci": 17, "onsekizinci": 18, "ondokuzuncu": 19, "yirminci": 20,
}

HEAD_RE = re.compile(
    r"^((?:(?:geçici|ek|mükerrer|muvakkat)\s+)*)madde[\s:\-–—\u2012.]*(\d+(?:/[a-zçğıöşü]+)?)",
    re.I,
)
ORD_HEAD_RE = re.compile(
    r"^(birinci|ikinci|üçüncü|ucuncu|dördüncü|dorduncu|beşinci|besinci|altıncı|altinci|"
    r"yedinci|sekizinci|dokuzuncu|onuncu|onbirinci|onikinci|onüçüncü|onucuncu|"
    r"ondördüncü|ondorduncu|onbeşinci|onbesinci|onaltıncı|onaltinci|onyedinci|"
    r"onsekizinci|ondokuzuncu|yirminci)\s+madde[\s:\-–—\u2012.]*",
    re.I,
)
INLINE_PAREN_RE = re.compile(
    r"\((?:Ek|Değişik|Mülga|İptal|Yeniden|Başlığı)[^)]*\)",
    re.I | re.S,
)
DATE_RE = re.compile(r"(?<!\d)(\d{1,2})[./](\d{1,2})[./]((?:19|20)\d{2})(?!\d)")
AYM_REF_RE = re.compile(
    r"E\s*[.:]*\s*(\d{4}\s*/\s*\d+)\s*[,;]?\s*(?:ve\s+)?K\s*[.:]*\s*(\d{4}\s*/\s*\d+)",
    re.I,
)
LAW_CHANGE_RE = re.compile(
    r"(?:(?P<tarih>\d{1,2}[./]\d{1,2}[./](?:19|20)\d{2})\s*[-–—]\s*)?"
    r"(?P<tur>KHK|CBK)?\s*[-/]?\s*"
    r"(?P<kanun_no>\d{1,4})\s*"
    r"(?:sayılı\s+(?:Kanunun|Kanun|KHK|CBK)\s*)?"
    r"(?:/\s*(?P<kaynak_madde>(?:geçici\s+|ek\s+)?\d+(?:/[a-zçğıöşü]+)?)\s*\.?\s*(?:md\.?|madde)?)?",
    re.I,
)
SON_SECTION_RE = re.compile(
    r"(?:KANUNA|KHK['’]?YE|KARARNAMEYE)\s+EK\s+VE\s+DEĞİŞİKLİK\s+GETİREN|"
    r"YÜRÜRLÜĞE\s+GİRİŞ\s+TARİH(?:İNİ|LERİNİ|İ)\s+GÖSTERİR",
    re.I,
)
MULGA_SLUG_RE = re.compile(r"yururlukten-kaldiril|mulga", re.I)

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")


def norm_tr(s: str) -> str:
    return str(s or "").replace("İ", "i").replace("I", "i").replace("ı", "i").lower()


def ascii_fold(s: str) -> str:
    s = str(s or "").translate(str.maketrans({
        "ç": "c", "Ç": "c", "ğ": "g", "Ğ": "g", "ı": "i", "İ": "i",
        "ö": "o", "Ö": "o", "ş": "s", "Ş": "s", "ü": "u", "Ü": "u",
        "â": "a", "î": "i", "û": "u",
    }))
    return unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()


def clean_ws(s: str) -> str:
    s = str(s or "").replace("\u00ad", "").replace("\u200b", "").replace("\ufeff", "")
    return re.sub(r"[ \t\u00a0\r]+", " ", s).strip()


def date_to_iso(d_str: str | None) -> str | None:
    if not d_str:
        return None
    s = str(d_str).strip().split("T", 1)[0]
    for fmt in ("%Y-%m-%d", "%d/%m/%Y", "%d.%m.%Y"):
        try:
            return datetime.strptime(s, fmt).date().isoformat()
        except ValueError:
            continue
    m = DATE_RE.search(s)
    if m:
        d, mo, y = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if 1 <= mo <= 12 and 1 <= d <= 31:
            return f"{y:04d}-{mo:02d}-{d:02d}"
    return None


def iso_to_tr(iso: str | None) -> str:
    if not iso:
        return ""
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})", str(iso))
    if m:
        return f"{m.group(3)}/{m.group(2)}/{m.group(1)}"
    return str(iso)


def canonical_key(raw_head: str, loose: bool = False) -> str | None:
    s = re.sub(r"^[\s#*]+", "", str(raw_head or ""))
    s = s.replace("**", "").strip()
    if not s:
        return None
    ns = norm_tr(s)
    # Match numeric heads: "MADDE 247 –", "Ek Madde 1-", "Geçici Madde 2-"
    m = HEAD_RE.match(ns)
    if m:
        kalan = ns[m.end():]
        if not loose:
            if re.match(r"^\s*\.?\s*\)", kalan):
                return None
            if not re.match(r"^\s*(?:[-–—\u2012:.*]|$|\((?:ek|değişik|mülga|iptal|yeniden|başliği))", kalan):
                return None
            if re.match(r"^\s*\.\s*(?:fikr|bend|bent|madd|cuml|paragraf|sayili|tarih|numarali|hukm)", kalan):
                return None
        prefix_toks = m.group(1).strip().split()
        prefix = "".join(ONEK_MAP.get(norm_tr(t), "") for t in prefix_toks)
        num = m.group(2).lower()
        return f"{prefix}{num}"
    # Match Turkish ordinal heads from old pre-1985 TBMM PDFs: "BİRİNCİ MADDE —"
    mo = ORD_HEAD_RE.match(ns)
    if mo:
        n = TURKISH_ORDINALS.get(norm_tr(mo.group(1)))
        if n:
            return str(n)
    return None


def title_overlap_score(t1: str, t2: str) -> float:
    stop = {"ve", "ile", "hakkinda", "dair", "bazi", "kanun", "kanunu", "kanunlarda", "degisiklik", "yapilmasina", "iliskin", "sayili"}
    w1 = {w for w in re.findall(r"[a-z0-9]+", ascii_fold(t1)) if len(w) >= 3 and w not in stop}
    w2 = {w for w in re.findall(r"[a-z0-9]+", ascii_fold(t2)) if len(w) >= 3 and w not in stop}
    if not w1 or not w2:
        return 0.0
    return len(w1 & w2) / max(len(w1), 1)


def decode_html_bytes(raw: bytes) -> str:
    head = raw[:2048].decode("ascii", errors="ignore").lower()
    m = re.search(r"charset\s*=\s*['\"]?([a-z0-9_-]+)", head)
    if m:
        enc = m.group(1).strip()
        if enc in ("windows-1254", "cp1254", "iso-8859-9", "latin5"):
            return raw.decode("windows-1254", errors="replace")
        if enc in ("utf-8", "utf8"):
            return raw.decode("utf-8", errors="replace")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError:
        return raw.decode("windows-1254", errors="replace")


def html_to_paragraphs(raw_html: str) -> list[str]:
    soup = BeautifulSoup(raw_html, "html.parser")
    for node in soup(["script", "style", "noscript", "head"]):
        node.decompose()
    paras: list[str] = []
    tags = soup.find_all(["p", "h1", "h2", "h3", "h4", "li"])
    if tags:
        for tag in tags:
            txt = re.sub(r"\s+", " ", clean_ws(html.unescape(tag.get_text(" ", strip=True))))
            if txt:
                paras.append(txt)
    else:
        txt = html.unescape(soup.get_text("\n"))
        for ln in txt.splitlines():
            ln = re.sub(r"\s+", " ", clean_ws(ln))
            if ln:
                paras.append(ln)
    return paras


def pdf_to_paragraphs(raw_pdf: bytes) -> list[str]:
    reader = PdfReader(io.BytesIO(raw_pdf))
    full = "\n".join((p.extract_text() or "") for p in reader.pages)
    # Join soft-hyphen / hard-hyphen line breaks typical of old TBMM Kanunlar Dergisi PDFs
    full = full.replace("\u00ad\n", "").replace("\u00ad", "")
    full = re.sub(r"([a-zçğıöşüA-ZÇĞİÖŞÜ])-\s*\n\s*([a-zçğıöşü])", r"\1\2", full)
    paras: list[str] = []
    buf: list[str] = []

    def flush() -> None:
        if buf:
            paras.append(clean_ws(" ".join(buf)))
            buf.clear()

    for ln in full.splitlines():
        s = clean_ws(ln)
        if not s:
            flush()
            continue
        if re.match(r"^[—\-–]\s*\d+\s*[—\-–]$", s):
            continue
        if canonical_key(s, loose=False) or re.match(r"^\(?[0-9]{1,2}\)?\s+[A-ZÇĞİÖŞÜ]|^\d+\.\s+[A-ZÇĞİÖŞÜ]|^[a-zçğıöşü]\)\s+", s):
            flush()
            buf.append(s)
        else:
            buf.append(s)
    flush()
    return [p for p in paras if p]


def split_articles(paras: list[str], stop_at_tables: bool = False) -> dict[str, str]:
    """Paragraf listesini canonical_key -> madde tam metni sözlüğüne böler."""
    arts: dict[str, list[str]] = {}
    cur_key: str | None = None
    for p in paras:
        s = p.replace("**", "").strip()
        if not s:
            continue
        if stop_at_tables and SON_SECTION_RE.search(s):
            break
        k = canonical_key(s, loose=False)
        if k:
            # Skip short cross-reference lines like "MADDE 5."? Keep all real headings.
            # Avoid overwriting if same key repeats inside a long PDF table of contents.
            cur_key = k
            if k not in arts:
                arts[k] = [s]
            else:
                # Prefer longer definition when PDF has TOC or repeated stub
                if len(s) > 40:
                    arts[k].append(s)
            continue
        if cur_key:
            arts[cur_key].append(s)
    return {k: "\n".join(v).strip() for k, v in arts.items() if v}


def format_hist_article_text(txt: str | None) -> str | None:
    """Word HTML/PDF'den gelen kırık satır sonlarını düzgün paragraflara birleştirir,
    tek başına kalan fıkra/bent işaretlerini toparlar ve madde sonunda kalan sonraki
    madde başlığı kırıntılarını temizler."""
    if not txt:
        return txt
    raw_lines = [re.sub(r"\s+", " ", clean_ws(ln)) for ln in str(txt).splitlines()]
    raw_lines = [ln for ln in raw_lines if ln]
    if not raw_lines:
        return None
    # Paragraf başı sayılabilecek satırlar (tek başına kalan “(5), (6), a), 1. dahil)
    para_start_re = re.compile(
        r"^(?:(?:EK\s+|GE[ÇC][İI]C[İI]\s+|M[ÜU]KERRER\s+)?MADDE\b|[“\"]?\(\d+(?:/[a-zçğıöşü]+)?\)(?:\s|$)|[“\"]?[a-zçğıöşü]\)(?:\s|$)|\d+[.)](?:\s|$))",
        re.I,
    )
    standalone_prefix_re = re.compile(
        r"^(?:MADDE|Madde|EK|Ek|GEÇİCİ|Geçici|MÜKERRER|Mükerrer|[“\"]?\(\d+(?:/[a-zçğıöşü]+)?\)|[“\"]?[a-zçğıöşü]\)|\d+[.)])$"
    )
    lone_quote_re = re.compile(r"^[“\"]$")
    paras: list[str] = []
    for ln in raw_lines:
        if not paras:
            paras.append(ln)
        elif lone_quote_re.match(paras[-1]):
            paras[-1] = paras[-1] + ln
        elif standalone_prefix_re.match(paras[-1]):
            prev_p = re.sub(r"^([“\"])\s+([a-zçğıöşü]\)|\(\d+)", r"\1\2", paras[-1])
            paras[-1] = prev_p + " " + ln
        elif para_start_re.match(ln):
            paras.append(ln)
        elif re.search(r"[.;:!?…”\"')]\s*$", paras[-1]) and len(ln) <= 95 and not re.match(r"^[a-zçğıöşü]", ln):
            # Kısa başlık satırını ayrı tut (sonraki adımda sondaysa kırpılabilsin)
            paras.append(ln)
        else:
            paras[-1] = paras[-1] + " " + ln

    # Satır/paragraf sonunda asılı kalmış "a)", "b)", "c)", "1)" işaretlerini sonraki paragrafın başına taşı
    dangling_re = re.compile(r"^(.*?[;:,.\s])([a-zçğıöşü]\)|\d+[.)])$")
    next_has_marker_re = re.compile(r"^(?:[a-zçğıöşü]\)|\d+[.)]|[“\"]?\(\d+(?:/[a-zçğıöşü]+)?\)|MADDE\b)", re.I)
    fixed_paras: list[str] = []
    i = 0
    while i < len(paras):
        cur_p = re.sub(r"^([“\"])\s+([a-zçğıöşü]\)|\(\d+)", r"\1\2", paras[i])
        if i + 1 < len(paras):
            m_d = dangling_re.match(cur_p)
            nxt_p = paras[i + 1]
            if m_d and not next_has_marker_re.match(nxt_p):
                head_txt = m_d.group(1).rstrip()
                marker = m_d.group(2)
                if head_txt and not re.match(r'^[“"]?\(\d+(?:/[a-zçğıöşü]+)?\)$', head_txt):
                    fixed_paras.append(head_txt)
                    paras[i + 1] = f"{marker} {nxt_p}"
                    i += 1
                    continue
                if head_txt:
                    fixed_paras.append(f"{head_txt} {marker} {nxt_p}")
                    i += 2
                    continue
                paras[i + 1] = f"{marker} {nxt_p}"
                i += 1
                continue
        fixed_paras.append(cur_p)
        i += 1
    paras = fixed_paras

    # Sonda kalmış sonraki madde/bölüm başlığı kırıntılarını temizle
    while len(paras) >= 2:
        last = paras[-1]
        prev = paras[-2]
        if (
            len(last) <= 90
            and not re.search(r"[.;:!?…”\"')]\s*$", last)
            and re.search(r"[.;:!?…”\"')]\s*$", prev)
            and not re.match(r"^(?:MADDE|Madde|\(\d+\)|“\(\d+\))", last)
        ):
            paras.pop()
            continue
        break
    return "\n".join(paras).strip() or None


def parse_md_articles_and_fns(raw_md: str) -> tuple[dict[str, str], dict[str, list[str]], dict[str, str]]:
    """acik-mevzuat metin.md dosyasından (maddeler, madde_dipnot_idleri, dipnotlar) çıkarır."""
    lines = raw_md.splitlines()
    # Extract markdown footnotes [^N]: ... and trailing Bedesten [N] ... blocks
    fns: dict[str, str] = {}
    cur_fn: str | None = None
    body_lines: list[str] = []
    in_tail = False
    for idx_ln, ln in enumerate(lines):
        m_fn = re.match(r"^\s*\[\^(\d+)\]:\s*(.*)$", ln)
        if m_fn:
            cur_fn = m_fn.group(1)
            fns[cur_fn] = m_fn.group(2).strip()
            continue
        if SON_SECTION_RE.search(ln.replace("**", "")):
            in_tail = True
            body_lines.append(ln)
            continue
        if in_tail:
            m_br = re.match(r"^\s*\[(\d+)\]\s*(.*)$", ln)
            if m_br:
                cur_fn = m_br.group(1)
                fns[cur_fn] = m_br.group(2).strip()
                continue
            if cur_fn is not None and ln.strip() and not re.match(r"^\s*\[\^?\d+\]", ln):
                fns[cur_fn] = (fns[cur_fn] + " " + ln.strip()).strip()
                continue
            if not ln.strip() and cur_fn is not None and fns.get(cur_fn):
                cur_fn = None
                continue
        if cur_fn is not None:
            if ln.startswith("  ") or ln.startswith("\t"):
                fns[cur_fn] += " " + ln.strip()
                continue
            if not ln.strip():
                cur_fn = None
                continue
            cur_fn = None
        if not in_tail:
            body_lines.append(ln)

    arts_buf: dict[str, list[str]] = {}
    art_fns: dict[str, list[str]] = {}
    cur_key: str | None = None
    for ln in body_lines:
        s = ln.replace("**", "").strip()
        if not s:
            continue
        if SON_SECTION_RE.search(s):
            break
        k = canonical_key(s, loose=False)
        if k:
            cur_key = k
            arts_buf.setdefault(k, []).append(s)
            for fm in re.findall(r"\[\^?(\d+)\]", s):
                art_fns.setdefault(k, [])
                if fm not in art_fns[k]:
                    art_fns[k].append(fm)
            continue
        if cur_key:
            arts_buf[cur_key].append(s)
            for fm in re.findall(r"\[\^?(\d+)\]", s):
                art_fns.setdefault(cur_key, [])
                if fm not in art_fns[cur_key]:
                    art_fns[cur_key].append(fm)

    arts = {k: "\n".join(v).strip() for k, v in arts_buf.items()}
    return arts, art_fns, fns


def extract_clause_events(text: str) -> list[dict[str, Any]]:
    """Parantez içi değişiklik notlarından ve dipnotlardan kronolojik olay listesi çıkarır."""
    events: list[dict[str, Any]] = []
    seen_keys: set[tuple[Any, ...]] = set()

    for m_par in INLINE_PAREN_RE.finditer(text):
        raw_paren = re.sub(r"\s+", " ", clean_ws(m_par.group(0)))
        inner = raw_paren[1:-1].strip()
        # Split multi-clause annotations by ';'
        # e.g. "(Değişik: 8/8/2011-KHK-650/27 md.; İptal: Anayasa Mahkemesinin 18/7/2012 ... E.:2011/113 K.:2012/108 ...; Yeniden düzenleme: 27/6/2013-6494/25 md.)"
        clauses = [c.strip() for c in inner.split(";") if c.strip()]
        # Re-merge AYM E./K. split by ';' inside same clause ("E.: 2024/197; K.: 2025/86")
        merged: list[str] = []
        for cl in clauses:
            if merged and re.match(r"^(?:K\s*[.:]|Kararı)", cl, re.I):
                merged[-1] += "; " + cl
            else:
                merged.append(cl)
        for cl in merged:
            low = norm_tr(cl)
            # Determine operation label
            if "iptal" in low and ("anayasa" in low or "e." in low or "e:" in low):
                islem = "İptal"
            elif low.startswith("yeniden"):
                islem = "Yeniden Düzenleme"
            elif low.startswith("değişik"):
                islem = "Değişik"
            elif low.startswith("ek"):
                islem = "Ek"
            elif low.startswith("mülga"):
                islem = "Mülga"
            elif low.startswith("başlığı"):
                islem = "Başlık Değişikliği"
            else:
                islem = "Değişiklik"

            # Check AYM decision reference
            m_aym = AYM_REF_RE.search(cl)
            if m_aym or ("anayasa mahkemesi" in low and "iptal" in low):
                esas = re.sub(r"\s+", "", m_aym.group(1)) if m_aym else None
                karar = re.sub(r"\s+", "", m_aym.group(2)) if m_aym else None
                m_dt = DATE_RE.search(cl)
                tarih_iso = date_to_iso(m_dt.group(0)) if m_dt else None
                # Target fikra hint right in clause or label ("İptal fıkra:")
                fk = None
                if "iptal fıkra" in low or "iptal:" in low:
                    mfk = re.search(r"(\d+)\s*(?:inci|ıncı|üncü|uncu|ncı|nci|ncü|ncu|\.)\s*fıkra", low)
                    if mfk:
                        fk = mfk.group(1)
                dedup = ("aym", esas, karar, tarih_iso)
                if esas and dedup not in seen_keys:
                    seen_keys.add(dedup)
                    events.append({
                        "tur": "aym",
                        "islem": "AYM İptal",
                        "esas_no": esas,
                        "karar_no": karar,
                        "tarih": tarih_iso,
                        "fikra_ipucu": fk,
                        "ham": raw_paren,
                    })
                continue

            # Regular Law / KHK / CBK amendment citation
            # Look for patterns like "2/3/2024-7499/16 md." or "16/7/2026-7589/16" or "8/8/2011-KHK-650/27 md."
            found_any = False
            for m_law in re.finditer(
                r"(?:(\d{1,2}[./]\d{1,2}[./](?:19|20)\d{2})\s*[-–—]\s*)?"
                r"(KHK|CBK)?\s*[-/]?\s*(\d{1,4})\s*/\s*(\d+(?:/[a-zçğıöşü]+)?)\s*(?:md\.?|madde)?",
                cl,
                re.I,
            ):
                t_raw, tur_raw, no_str, km_str = m_law.groups()
                # Guard against matching E:2022/145 or dates like 2/3/2024
                if re.match(r"^(?:19|20)\d{2}$", no_str):
                    continue
                if t_raw is None and not tur_raw:
                    # Only accept bare NNNN/MM if followed by md. or preceded by "ile"
                    tail = cl[m_law.end():m_law.end() + 8]
                    if not re.search(r"md|madde", cl[max(0, m_law.start() - 4):m_law.end() + 10], re.I):
                        continue
                    _ = tail
                tarih_iso = date_to_iso(t_raw) if t_raw else None
                tur_tag = (tur_raw or "KANUN").upper()
                if tur_tag != "KANUN":
                    # Explicitly tag KHK / CBK so we never mistakenly look up Law 650 for KHK-650!
                    dedup = ("khk", tur_tag, no_str, km_str, tarih_iso)
                    if dedup not in seen_keys:
                        seen_keys.add(dedup)
                        events.append({
                            "tur": "degisiklik",
                            "kaynak_tur": tur_tag,
                            "islem": islem,
                            "kanun_no": no_str,
                            "kaynak_madde": km_str,
                            "tarih": tarih_iso,
                            "etiket": f"{tur_tag}-{no_str} m. {km_str}",
                            "ham": raw_paren,
                        })
                    found_any = True
                    continue
                dedup = ("law", no_str, km_str, tarih_iso)
                if dedup not in seen_keys:
                    seen_keys.add(dedup)
                    events.append({
                        "tur": "degisiklik",
                        "kaynak_tur": "KANUN",
                        "islem": islem,
                        "kanun_no": no_str,
                        "kaynak_madde": km_str,
                        "tarih": tarih_iso,
                        "etiket": f"{no_str} sayılı Kanun m. {km_str}",
                        "ham": raw_paren,
                    })
                found_any = True
            if not found_any:
                # Fallback: "25/5/2005 tarihli ve 5353 sayılı Kanun"
                m_alt = re.search(
                    r"(\d{1,2}[./]\d{1,2}[./](?:19|20)\d{2})[^0-9]{0,25}?(\d{1,4})\s*sayılı",
                    cl,
                    re.I,
                )
                if m_alt and not re.search(r"\b(?:KHK|CBK|Kanun Hükmünde)\b", cl, re.I):
                    tarih_iso = date_to_iso(m_alt.group(1))
                    no_str = m_alt.group(2)
                    dedup = ("law", no_str, None, tarih_iso)
                    if dedup not in seen_keys:
                        seen_keys.add(dedup)
                        events.append({
                            "tur": "degisiklik",
                            "kaynak_tur": "KANUN",
                            "islem": islem,
                            "kanun_no": no_str,
                            "kaynak_madde": None,
                            "tarih": tarih_iso,
                            "etiket": f"{no_str} sayılı Kanun",
                            "ham": raw_paren,
                        })

    return events


def extract_fikra(article_text: str, fikra_no: str | None) -> str | None:
    """Madde metninden belirtilen fıkrayı '(3) ...' ayıklar."""
    if not article_text or not fikra_no:
        return None
    f = str(fikra_no).strip()
    # Try "(3) ..." format
    m = re.search(
        rf"(?:^|\n)\s*\({re.escape(f)}\)\s+(.*?)(?=\n\s*\(\d+\)\s+|\Z)",
        article_text,
        re.S,
    )
    if m:
        return f"({f}) " + m.group(1).strip()
    # Try inline "(3) ... (4)"
    m2 = re.search(
        rf"\({re.escape(f)}\)\s+(.*?)(?=\s*\({int(f) + 1 if f.isdigit() else 0}\)\s+|\Z)",
        article_text,
        re.S,
    )
    if m2 and len(m2.group(1).strip()) >= 12:
        return f"({f}) " + m2.group(1).strip()
    return None


def find_amending_article_text(
    amending_arts: dict[str, str],
    target_law_no: str,
    target_key: str,
    kaynak_madde: str | None = None,
    target_title: str = "",
) -> tuple[str | None, str | None]:
    """Değişiklik kanunundan hedef (law_no, target_key) maddesini değiştiren hükmü bulur.

    Dönüş: (eslesen_kaynak_madde, metin)
    """
    if not amending_arts:
        return None, None

    # Build target article search regex
    m_tk = re.match(r"^(gecici|ek|mukerrer)?(\d+(?:/[a-zçğıöşü]+)?)$", target_key)
    if m_tk:
        tp, tn = m_tk.group(1) or "", m_tk.group(2)
        if tp == "gecici":
            art_pat = re.compile(rf"ge[çc]ici\s+madde\s*{re.escape(tn)}\b|ge[çc]ici\s+{re.escape(tn)}\s*(?:nci|ncı|ncü|ncu|\.|inci|ıncı|üncü|uncu)", re.I)
        elif tp == "ek":
            art_pat = re.compile(rf"ek\s+madde\s*{re.escape(tn)}\b|ek\s+{re.escape(tn)}\s*(?:nci|ncı|ncü|ncu|\.|inci|ıncı|üncü|uncu)", re.I)
        elif tp == "mukerrer":
            art_pat = re.compile(rf"m[üu]kerrer\s+(?:madde\s*)?{re.escape(tn)}\b", re.I)
        else:
            art_pat = re.compile(rf"(?<!\d){re.escape(tn)}\s*(?:nci|ncı|üncü|uncu|ncı|nce|\.|inci|ıncı)?\s*madde(?:s|y|n|i|\b)", re.I)
    else:
        art_pat = None

    law_pat = re.compile(rf"(?<!\d){re.escape(str(target_law_no))}\s*say[ıi]l[ıi]", re.I)
    t_fold = ascii_fold(target_title or "").strip()
    title_pat = re.compile(re.escape(t_fold[:-1] if t_fold.endswith("kanunu") else t_fold), re.I) if len(t_fold) >= 10 else None

    def _mentions_law(txt: str) -> bool:
        if law_pat.search(txt):
            return True
        if title_pat and title_pat.search(ascii_fold(txt)):
            return True
        return False

    # 1. Try explicit kaynak_madde first, validating that it mentions target law AND target article
    if kaynak_madde:
        km = canonical_key(f"Madde {kaynak_madde}", loose=True) or str(kaynak_madde).lower()
        cand = amending_arts.get(km)
        if cand and _mentions_law(cand) and (not art_pat or art_pat.search(cand)):
            return km, cand

    # 2. Scan all articles of amending law for both target law AND target_key
    for km, txt in amending_arts.items():
        if _mentions_law(txt) and art_pat and art_pat.search(txt):
            return km, txt

    return None, None


class TarihceFetcher:
    """TBMM ve AYM açık API istemcisi (disk önbellekli ve nazik hız sınırlı)."""

    def __init__(self, cache_dir: Path, delay: float = 0.30, timeout: int = 25):
        self.cache_dir = cache_dir
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        self.delay = max(0.0, delay)
        self.timeout = timeout
        self._last_req = 0.0
        self._tbmm_ready = False
        self._aym_ready = False

        self.tbmm_s = requests.Session()
        self.tbmm_s.headers["User-Agent"] = BROWSER_UA

        self.aym_s = requests.Session()
        self.aym_s.headers.update({
            "User-Agent": BROWSER_UA,
            "Accept": "application/json, text/plain, */*",
            "Origin": AYM_BASE,
            "Referer": f"{AYM_BASE}/kbb/pages/search/NormDenetimi",
        })

        self._mem_tbmm: dict[str, dict[str, Any] | None] = {}
        self._mem_aym: dict[str, dict[str, Any] | None] = {}

    def _pace(self) -> None:
        dt = time.monotonic() - self._last_req
        if dt < self.delay:
            time.sleep(self.delay - dt)
        self._last_req = time.monotonic()

    def _cache_path(self, group: str, key: str) -> Path:
        safe = re.sub(r"[^a-zA-Z0-9_.-]+", "_", key)
        if len(safe) > 120:
            safe = safe[:80] + "_" + hashlib.sha1(key.encode("utf-8")).hexdigest()[:12]
        p = self.cache_dir / group / f"{safe}.json"
        p.parent.mkdir(parents=True, exist_ok=True)
        return p

    def _read_cache(self, group: str, key: str) -> tuple[bool, Any]:
        p = self._cache_path(group, key)
        if p.exists():
            try:
                return True, json.loads(p.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                pass
        return False, None

    def _write_cache(self, group: str, key: str, value: Any) -> None:
        p = self._cache_path(group, key)
        p.write_text(json.dumps(value, ensure_ascii=False), encoding="utf-8")

    def _warm_tbmm(self) -> None:
        if self._tbmm_ready:
            return
        self._pace()
        try:
            self.tbmm_s.get(f"{TBMM_BASE}/Yasama/Kanunlar", timeout=self.timeout)
        except requests.RequestException:
            pass
        self._tbmm_ready = True

    def _warm_aym(self) -> None:
        if self._aym_ready:
            return
        self._pace()
        try:
            self.aym_s.get(f"{AYM_BASE}/kbb/", timeout=self.timeout)
        except requests.RequestException:
            pass
        self._aym_ready = True

    def _row_matches(self, row_date: str | None, row_title: str, target_year: int | None, target_title: str) -> bool:
        iso = date_to_iso(row_date)
        ry = int(iso[:4]) if iso else None
        if target_year and ry:
            if abs(ry - target_year) <= 1:
                return True
            return False
        if target_title:
            return title_overlap_score(target_title, row_title) >= 0.45
        return True

    def fetch_tbmm_law(
        self,
        law_no: str,
        target_year: int | None = None,
        target_title: str = "",
    ) -> dict[str, Any] | None:
        """TBMM modern (1999+) veya eski (1920-1999) arşivden kanun metnini ve maddelerini döndürür."""
        ck = f"{law_no}_{target_year or 'any'}"
        if ck in self._mem_tbmm:
            return self._mem_tbmm[ck]
        hit, cached = self._read_cache("tbmm", ck)
        if hit:
            self._mem_tbmm[ck] = cached
            return cached

        result: dict[str, Any] | None = None
        # 1. Try modern archive (www.tbmm.gov.tr)
        if target_year is None or target_year >= 1998:
            result = self._fetch_tbmm_modern(law_no, target_year, target_title)
        # 2. Fall back to pre-1999 archive (www5.tbmm.gov.tr)
        if result is None and (target_year is None or target_year <= 2003):
            result = self._fetch_tbmm_legacy(law_no, target_year, target_title)

        self._write_cache("tbmm", ck, result)
        self._mem_tbmm[ck] = result
        return result

    def _fetch_tbmm_modern(
        self,
        law_no: str,
        target_year: int | None,
        target_title: str,
    ) -> dict[str, Any] | None:
        self._warm_tbmm()
        try:
            self._pace()
            r = self.tbmm_s.get(
                f"{TBMM_BASE}/Yasama/Kanun-Sorgu-Sonuc-Sayfa",
                params={"draw": 1, "start": 0, "length": 10, "KanunNumarasi": law_no},
                timeout=self.timeout,
            )
            if r.status_code != 200:
                return None
            rows = r.json().get("data") or []
        except (requests.RequestException, ValueError):
            return None

        picked = None
        for row in rows:
            if self._row_matches(row.get("kabulTarihi"), row.get("basligi") or "", target_year, target_title):
                picked = row
                break
        if not picked:
            return None

        m = re.search(r'href="([^"]+)"', picked.get("kanunlarNoLink") or "")
        if not m:
            return None
        detail_url = TBMM_BASE + m.group(1)
        guid = m.group(1).rstrip("/").rsplit("/", 1)[-1]
        kabul_iso = date_to_iso(picked.get("kabulTarihi"))
        portal_url = (
            f"https://mevzuat.tbmm.gov.tr/Kanun/KanunDetay"
            f"?YasamaKanunId={guid.lower()}&kanunNumarasi={law_no}&kaynak=Normal#step-9"
        )

        cdn_url = None
        arts: dict[str, str] = {}
        try:
            self._pace()
            rd = self.tbmm_s.get(detail_url, timeout=self.timeout)
            if rd.status_code == 200:
                m_cdn = re.search(r'https://cdn\.tbmm\.gov\.tr/KKBSPublicFile/[^"\'<> ]+\.(?:html?|pdf)', rd.text, re.I)
                if m_cdn:
                    cdn_url = m_cdn.group(0)
                    self._pace()
                    rc = self.tbmm_s.get(cdn_url, timeout=max(self.timeout, 35))
                    if rc.status_code == 200:
                        if cdn_url.lower().endswith(".pdf") or rc.content.startswith(b"%PDF"):
                            paras = pdf_to_paragraphs(rc.content)
                        else:
                            paras = html_to_paragraphs(decode_html_bytes(rc.content))
                        arts = split_articles(paras)
        except requests.RequestException:
            pass

        return {
            "source": "tbmm_modern",
            "law_no": str(law_no),
            "guid": guid,
            "kabul_tarihi": kabul_iso,
            "baslik": clean_ws(picked.get("basligi") or ""),
            "metin_url": cdn_url,
            "detay_url": portal_url,
            "arts": arts,
        }

    def _fetch_tbmm_legacy(
        self,
        law_no: str,
        target_year: int | None,
        target_title: str,
    ) -> dict[str, Any] | None:
        if not target_year and not target_title:
            return None
        try:
            self._pace()
            r = self.tbmm_s.post(
                f"{TBMM5_BASE}/develop/owa/kanunlar_erisim.sorgula",
                data={"pkanunno": str(law_no), "pkelime": "", "q": "2"},
                timeout=self.timeout,
            )
            if r.status_code != 200:
                return None
            txt = r.content.decode("windows-1254", errors="replace")
        except requests.RequestException:
            return None

        soup = BeautifulSoup(txt, "html.parser")
        picked_pdf = None
        picked_date = None
        picked_title = ""
        for tr in soup.find_all("tr"):
            row_txt = clean_ws(tr.get_text(" ", strip=True))
            if f"KANUN NO:{law_no}" not in row_txt and f"KANUN NO: {law_no}" not in row_txt:
                continue
            m_dt = re.search(r"Kabul Tarihi\s*:\s*(\d{1,2}[./]\d{1,2}[./]\d{4})", row_txt, re.I)
            r_date = m_dt.group(1) if m_dt else None
            m_ti = re.search(rf"KANUN NO:\s*{re.escape(str(law_no))}\s*:\s*(.*?)\s*Kabul Tarihi", row_txt, re.I)
            r_title = clean_ws(m_ti.group(1)) if m_ti else row_txt[:120]
            if not self._row_matches(r_date, r_title, target_year, target_title):
                continue
            for a in tr.find_all("a", href=True):
                href = a["href"]
                if "KANUNLAR_KARARLAR" in href and href.lower().endswith(".pdf"):
                    picked_pdf = href.replace("http://www5.tbmm.gov.tr", TBMM5_BASE)
                    picked_date = date_to_iso(r_date)
                    picked_title = r_title
                    break
            if picked_pdf:
                break

        if not picked_pdf:
            return None

        arts: dict[str, str] = {}
        try:
            self._pace()
            rp = self.tbmm_s.get(picked_pdf, timeout=max(self.timeout, 40))
            if rp.status_code == 200 and rp.content.startswith(b"%PDF"):
                paras = pdf_to_paragraphs(rp.content)
                arts = split_articles(paras)
        except Exception:
            pass

        return {
            "source": "tbmm_legacy",
            "law_no": str(law_no),
            "guid": None,
            "kabul_tarihi": picked_date,
            "baslik": picked_title,
            "metin_url": picked_pdf,
            "detay_url": picked_pdf,
            "arts": arts,
        }

    def fetch_aym_decision(
        self,
        esas_no: str,
        karar_no: str | None = None,
        law_no: str | None = None,
        decision_date_iso: str | None = None,
    ) -> dict[str, Any] | None:
        """AYM Norm Denetimi açık arama API'sinden karar özetini ve erteleme/dayanak bilgisini getirir."""
        ck = f"{esas_no}_{karar_no or 'any'}"
        if ck in self._mem_aym:
            return self._mem_aym[ck]
        hit, cached = self._read_cache("aym", ck)
        if hit:
            self._mem_aym[ck] = cached
            return cached

        self._warm_aym()
        result: dict[str, Any] | None = None
        payloads = []
        if esas_no and karar_no:
            payloads.append({"page": 0, "size": 5, "kararTipi": "NormDenetimi", "esasNo": esas_no, "kararNo": karar_no})
        if esas_no:
            payloads.append({"page": 0, "size": 10, "kararTipi": "NormDenetimi", "esasNo": esas_no})

        for pl in payloads:
            try:
                self._pace()
                r = self.aym_s.post(f"{AYM_BASE}/api/core/public/search", json=pl, timeout=self.timeout)
                if r.status_code != 200 or "application/json" not in (r.headers.get("content-type") or "").lower():
                    continue
                items = (r.json() or {}).get("data") or []
            except (requests.RequestException, ValueError):
                continue
            picked = None
            for it in items:
                if karar_no and it.get("kararNo") == karar_no:
                    picked = it
                    break
            if not picked and decision_date_iso:
                for it in items:
                    if it.get("kararTarihi") == decision_date_iso:
                        picked = it
                        break
            if not picked and law_no and items:
                for it in items:
                    konu = str(it.get("kararKonusu") or "")
                    if re.search(rf"(?<!\d){re.escape(str(law_no))}\s*sayılı", konu, re.I):
                        picked = it
                        break
            if picked:
                konu_plain = clean_ws(BeautifulSoup(str(picked.get("kararKonusu") or ""), "html.parser").get_text(" ", strip=True))
                kno = picked.get("kararNo") or karar_no or ""
                inceleme = []
                for gr in (picked.get("normDenetimiIncelemeGerekceleri") or []):
                    mnums = [
                        {
                            "madde": str(mn.get("maddeNumarasi") or ""),
                            "fikra": str(mn.get("fikra") or "") if mn.get("fikra") else None,
                            "bent": str(mn.get("bent") or "") if mn.get("bent") else None,
                        }
                        for mn in (gr.get("maddeNumaralari") or [])
                    ]
                    dayanak = [str(dh.get("hukum") or "") for dh in (gr.get("dayanakAnayasaHukumList") or []) if dh.get("hukum")]
                    inceleme.append({
                        "erteleme": gr.get("kararYururlulukDurumu") or gr.get("ertelemeSuresi") or None,
                        "dayanak": ", ".join(dayanak) if dayanak else None,
                        "maddeler": mnums,
                    })
                result = {
                    "id": picked.get("id"),
                    "esas_no": picked.get("esasNo") or esas_no,
                    "karar_no": kno,
                    "karar_tarihi": date_to_iso(picked.get("kararTarihi")),
                    "rg_tarihi": date_to_iso(picked.get("resmiGazeteTarihi")),
                    "rg_sayisi": str(picked.get("resmiGazeteSayisi") or "") or None,
                    "sonuc": picked.get("kararTuruDosyaSonucuLabel") or None,
                    "konu": konu_plain[:1200],
                    "url": f"https://normkararlarbilgibankasi.anayasa.gov.tr/kbb/ND/{kno}" if kno else None,
                    "inceleme": inceleme,
                }
                break

        self._write_cache("aym", ck, result)
        self._mem_aym[ck] = result
        return result


def find_mulga_texts(law_no: str) -> dict[str, list[tuple[str, str]]]:
    """acik-mevzuat içindeki kardeş MULGA dosyasından eski madde metinlerini döndürür."""
    out: dict[str, list[tuple[str, str]]] = {}
    for p in sorted(LAWS_DIR.glob(f"{law_no}-*")):
        if not MULGA_SLUG_RE.search(p.name):
            continue
        md_path = p / "metin.md"
        if not md_path.exists():
            continue
        raw = md_path.read_text(encoding="utf-8", errors="replace")
        bolum = ""
        cur_k: str | None = None
        buf: list[str] = []

        def flush() -> None:
            if cur_k and buf:
                out.setdefault(cur_k, []).append((bolum, "\n".join(buf).strip()))
            buf.clear()

        for ln in raw.splitlines():
            s = clean_ws(ln.replace("**", ""))
            if not s or re.match(r"^\d+(?:-\d+)?$", s):
                continue
            if re.match(r"^\d+[ \t]*[-–—.][ \t]*[\d/]+.*(?:sayılı|Kararı)", s, re.I):
                flush()
                cur_k = None
                bolum = s
                continue
            if re.match(r"^(?:[-_–—]{5,}|\d{1,4}\s+SAYILI\s+KANUNA\s+EK)", s, re.I):
                flush()
                cur_k = None
                continue
            hk = canonical_key(s, loose=True)
            if hk:
                flush()
                cur_k = hk
                buf.append(s)
                continue
            if cur_k:
                buf.append(s)
        flush()
    return out


def _expand_article_cell(cell: str) -> list[str]:
    """'139, 193, Geçici Madde 5, 247-249' -> ['139', '193', 'gecici5', '247', '248', '249']"""
    out: list[str] = []
    c = norm_tr(re.sub(r"\s+", " ", cell.replace("**", "")))
    son_p = ""
    for item in re.split(r"\s*(?:[,;]|\bve\b)\s*", c):
        item = item.strip()
        if not item:
            continue
        if re.search(r"\bmadde(?:ler[iı]?)?\b", item):
            son_p = ""
            item = re.sub(r"\bmadde(?:ler[iı]?)?\b", "", item).strip()
        p = ""
        while True:
            mm = re.match(r"^(geçici|ek|mükerrer|muvakkat)\s+", item)
            if not mm:
                break
            p += ONEK_MAP.get(mm.group(1), "")
            item = item[mm.end():].strip()
        if p:
            son_p = p
        else:
            p = son_p
        mr = re.match(r"^(\d+)\s*[-–—]\s*(\d+)$", item)
        if mr:
            a, b = int(mr.group(1)), int(mr.group(2))
            if 0 <= b - a <= 40:
                out.extend(f"{p}{x}" for x in range(a, b + 1))
        elif re.match(r"^\d+(?:/[a-zçğıöşü]+)?$", item):
            out.append(f"{p}{item}")
    return out


def extract_table_events(raw_md: str) -> dict[str, list[dict[str, Any]]]:
    """Kanun sonundaki DEĞİŞİKLİK TABLOSU'ndan madde bazlı AYM iptal kayıtlarını çıkarır."""
    t = raw_md.replace("**", "")
    t = re.sub(r"\\([().\[\]])", r"\1", t)
    m = SON_SECTION_RE.search(t)
    if not m:
        return {}
    tbl = t[m.end():]
    tbl = re.sub(r"^[ \t]*\[\^\d+\]:.*$", "", tbl, flags=re.M)
    tbl = re.sub(r"\[\^?\d+\]", "", tbl)
    blocks = []
    for b in re.split(r"\n[ \t]*\n+", tbl):
        b = re.sub(r"\s+", " ", clean_ws(b))
        if not b:
            continue
        if re.match(r"^(?:TABLO$|Sayısı$|Resm[îi]\s+Gazete|KANUNA EK|ANAYASA MAHKEMESİ TARAFINDAN|YÜRÜRLÜĞE GİRİŞ|Değiştiren|Değişikliğin|Tarihi$)", b, re.I):
            continue
        blocks.append(b)

    def _is_date_blk(s: str) -> bool:
        return bool(re.match(r"^\(?\d{1,2}[./]\d{1,2}[./]\d{4}\)?", s) or re.search(r"(?:yayımı|yayımlandığı|yürürlüğe|başlayarak|ay\s+sonra|yıl\s+sonra|tarihinde)", s, re.I))

    out: dict[str, list[dict[str, Any]]] = {}
    i = 0
    nb = len(blocks)
    while i < nb:
        b = blocks[i]
        if re.match(r"^Anayasa\s+Mahkemesi", b, re.I) or (re.search(r"E\s*[.:]*\s*\d{4}/\d+", b) and re.search(r"K\s*[.:]*\s*\d{4}/\d+", b)):
            m_aym = AYM_REF_RE.search(b)
            if m_aym:
                esas = re.sub(r"\s+", "", m_aym.group(1))
                karar = re.sub(r"\s+", "", m_aym.group(2))
                m_dt = DATE_RE.search(b)
                dt_iso = date_to_iso(m_dt.group(0)) if m_dt else None
                arts_blk = ""
                if i + 1 < nb and not _is_date_blk(blocks[i + 1]) and not re.match(r"^(?:Anayasa\s+Mahkemesi|KHK|CBK)", blocks[i + 1], re.I):
                    arts_blk = blocks[i + 1]
                    i += 1
                elif i + 2 < nb and _is_date_blk(blocks[i + 1]) and not _is_date_blk(blocks[i + 2]):
                    arts_blk = blocks[i + 2]
                    i += 2
                for key in _expand_article_cell(arts_blk):
                    out.setdefault(key, []).append({
                        "tur": "aym",
                        "islem": "AYM İptal",
                        "esas_no": esas,
                        "karar_no": karar,
                        "tarih": dt_iso,
                        "fikra_ipucu": None,
                        "ham": b,
                    })
        i += 1
    return out


def _pick_prior_text_for_aym(
    prior_snaps: list[tuple[str, str]],
    orig_txt: str | None,
    orig_date: str | None,
    law_no: str,
    fikra: str | None,
) -> tuple[str | None, str | None]:
    """AYM iptalinden önceki en uygun TBMM metnini ve kaynağını seçer (kronolojik teselsül uyumlu)."""
    if not prior_snaps:
        return None, None
    fk = str(fikra).strip() if fikra else ""
    if fk:
        shift = 0
        for src_lbl, snap_txt in reversed(prior_snaps):
            eff_fk = str(int(fk) - shift) if fk.isdigit() and int(fk) - shift >= 1 else fk
            cand = extract_fikra(snap_txt, eff_fk)
            if cand:
                if shift == 0:
                    return cand, src_lbl
                return cand, f"{src_lbl} (teselsül öncesi f.{eff_fk} → f.{fk})"
            norm_s = ascii_fold(snap_txt)
            if fk.isdigit() and "teselsul" in norm_s:
                if "eklen" in norm_s:
                    added_nums = {
                        int(m_f.group(1))
                        for m_f in re.finditer(r'(?:^|\n)\s*[“"]?\((\d+)\)', snap_txt)
                    }
                    try:
                        eff_int = int(eff_fk)
                    except ValueError:
                        eff_int = int(fk)
                    smaller = [num for num in added_nums if num < eff_int]
                    shift += len(smaller) if smaller else 1
                elif "kaldir" in norm_s or "cikar" in norm_s:
                    shift -= 1
    # Fıkra yoksa veya doğrudan ayrıştırılamadıysa en güncel snapshot yerine ilk tam madde metnini tercih et
    # (kısmi "Ek" fıkralar asıl maddeyi gizlemesin)
    last_src, last_txt = prior_snaps[-1]
    if orig_txt and last_txt != orig_txt and len(last_txt) < len(orig_txt) * 0.6 and "eklenmiştir" in norm_tr(last_txt):
        orig_lbl = f"{law_no} İlk Metin ({iso_to_tr(orig_date)})" if orig_date else f"{law_no} İlk Metin"
        return orig_txt, orig_lbl
    return last_txt, last_src


def build_history_for_law(law_dir: Path, fetcher: TarihceFetcher) -> dict[str, Any] | None:
    meta_path = law_dir / "ustveri.json"
    md_path = law_dir / "metin.md"
    if not meta_path.exists() or not md_path.exists():
        return None
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    if meta.get("source_type") != "KANUN":
        return None
    law_no = str(meta.get("law_number") or "").strip()
    if not law_no:
        return None
    slug = law_dir.name
    title = str(meta.get("title") or "")
    accepted = date_to_iso(meta.get("accepted_date"))
    accepted_year = int(accepted[:4]) if accepted else None

    raw_md = md_path.read_text(encoding="utf-8", errors="replace")
    cur_arts, art_fns, fns = parse_md_articles_and_fns(raw_md)
    tbl_aym_map = extract_table_events(raw_md)
    mulga_map = find_mulga_texts(law_no)

    # Fetch original enacted law text from TBMM
    tbmm_orig = fetcher.fetch_tbmm_law(law_no, accepted_year, title)
    orig_arts = (tbmm_orig or {}).get("arts") or {}
    orig_date = (tbmm_orig or {}).get("kabul_tarihi") or accepted

    maddeler_out: dict[str, Any] = {}
    total_changes = 0
    total_aym = 0
    ilk_metin_say = 0

    all_keys = list(cur_arts.keys())
    for tk in tbl_aym_map:
        if tk not in cur_arts:
            all_keys.append(tk)

    for key in all_keys:
        cur_txt = cur_arts.get(key, "")
        # Gather inline annotations + linked footnotes
        scan_text = cur_txt
        for fid in art_fns.get(key, []):
            if fid in fns:
                scan_text += "\n" + fns[fid]
        raw_events = extract_clause_events(scan_text)
        # Merge AYM events discovered in end-of-law DEĞİŞİKLİK TABLOSU
        seen_esas = {e.get("esas_no") for e in raw_events if e.get("tur") == "aym" and e.get("esas_no")}
        for tev in tbl_aym_map.get(key, []):
            if tev.get("esas_no") and tev["esas_no"] not in seen_esas:
                raw_events.append(tev)
                seen_esas.add(tev["esas_no"])
        orig_txt = orig_arts.get(key)

        if not raw_events:
            # Skip unchanged articles to keep tarihce.json lightweight
            continue

        olaylar: list[dict[str, Any]] = []
        # Resolve amendments & AYM decisions
        for ev in raw_events:
            if ev["tur"] == "degisiklik":
                ev_out: dict[str, Any] = {
                    "tur": "degisiklik",
                    "kaynak_tur": ev.get("kaynak_tur", "KANUN"),
                    "islem": ev["islem"],
                    "tarih": ev.get("tarih"),
                    "kanun_no": ev.get("kanun_no"),
                    "kaynak_madde": ev.get("kaynak_madde"),
                    "etiket": ev.get("etiket"),
                    "metin": None,
                    "url": None,
                }
                if ev.get("kaynak_tur") == "KANUN" and ev.get("kanun_no"):
                    ev_year = int(ev["tarih"][:4]) if ev.get("tarih") else None
                    amend_law = fetcher.fetch_tbmm_law(ev["kanun_no"], ev_year, "")
                    if amend_law:
                        ev_out["url"] = amend_law.get("detay_url")
                        if not ev_out["tarih"] and amend_law.get("kabul_tarihi"):
                            ev_out["tarih"] = amend_law["kabul_tarihi"]
                        matched_km, matched_txt = find_amending_article_text(
                            amend_law.get("arts") or {},
                            law_no,
                            key,
                            ev.get("kaynak_madde"),
                            target_title=title,
                        )
                        if matched_txt:
                            ev_out["kaynak_madde"] = matched_km or ev_out["kaynak_madde"]
                            ev_out["metin"] = format_hist_article_text(matched_txt)
                olaylar.append(ev_out)
                total_changes += 1
            elif ev["tur"] == "aym":
                aym_info = fetcher.fetch_aym_decision(
                    ev.get("esas_no") or "",
                    ev.get("karar_no"),
                    law_no=law_no,
                    decision_date_iso=ev.get("tarih"),
                )
                fikra_hit = ev.get("fikra_ipucu")
                erteleme = None
                dayanak = None
                if aym_info:
                    num_only = re.sub(r"^(?:gecici|ek|mukerrer)", "", key)
                    for inc in aym_info.get("inceleme") or []:
                        for mn in inc.get("maddeler") or []:
                            if str(mn.get("madde") or "") == num_only:
                                erteleme = erteleme or inc.get("erteleme")
                                dayanak = dayanak or inc.get("dayanak")
                                if not fikra_hit and mn.get("fikra"):
                                    fikra_hit = str(mn["fikra"])
                aym_out: dict[str, Any] = {
                    "tur": "aym",
                    "islem": "AYM İptal",
                    "tarih": (aym_info or {}).get("karar_tarihi") or ev.get("tarih"),
                    "esas_no": (aym_info or {}).get("esas_no") or ev.get("esas_no"),
                    "karar_no": (aym_info or {}).get("karar_no") or ev.get("karar_no"),
                    "rg_tarihi": (aym_info or {}).get("rg_tarihi"),
                    "rg_sayisi": (aym_info or {}).get("rg_sayisi"),
                    "sonuc": (aym_info or {}).get("sonuc") or "İptal",
                    "erteleme": erteleme,
                    "dayanak": dayanak,
                    "fikra": fikra_hit,
                    "konu": (aym_info or {}).get("konu"),
                    "url": (aym_info or {}).get("url"),
                    "onceki_metin": None,
                    "onceki_kaynak": None,
                }
                olaylar.append(aym_out)
                total_aym += 1

        # Sort chronologically by date (undated kept after dated in original order)
        olaylar.sort(key=lambda x: (x.get("tarih") or "9999-99-99", 0 if x["tur"] == "degisiklik" else 1))

        # Reconstruct onceki_metin for every AYM event from prior TBMM snapshots or mülga archive
        prior_snaps: list[tuple[str, str]] = []
        if orig_txt:
            orig_lbl = f"{law_no} İlk Metin ({iso_to_tr(orig_date)})" if orig_date else f"{law_no} İlk Metin"
            prior_snaps.append((orig_lbl, orig_txt))
        for ev in olaylar:
            if ev["tur"] == "degisiklik" and ev.get("metin"):
                src_dt = iso_to_tr(ev.get("tarih"))
                src_lbl = f"{ev.get('etiket') or ev.get('kanun_no')}" + (f" ({src_dt})" if src_dt else "")
                prior_snaps.append((src_lbl, ev["metin"]))
            elif ev["tur"] == "aym":
                fk = ev.get("fikra")
                chosen_txt, chosen_src = _pick_prior_text_for_aym(prior_snaps, orig_txt, orig_date, law_no, fk)
                if chosen_txt:
                    ev["onceki_metin"] = format_hist_article_text(chosen_txt)
                    ev["onceki_kaynak"] = chosen_src
                elif key in mulga_map and mulga_map[key]:
                    bol, mtxt = mulga_map[key][-1]
                    ev["onceki_metin"] = format_hist_article_text(mtxt)
                    ev["onceki_kaynak"] = f"UYAP Mülga Arşivi ({bol})" if bol else "UYAP Mülga Arşivi"
                # If linked footnotes quote an annulled phrase ("...ibaresinin..."), append it as context
                if not ev.get("onceki_metin"):
                    fn_hits = []
                    for fid in art_fns.get(key, []):
                        ft = fns.get(fid, "")
                        if ev.get("esas_no") and ev["esas_no"].replace(" ", "") in ft.replace(" ", ""):
                            fn_hits.append(re.sub(r"\s+", " ", ft).strip())
                    if fn_hits:
                        ev["onceki_metin"] = format_hist_article_text("\n".join(fn_hits))
                        ev["onceki_kaynak"] = "UYAP Madde Dipnotu"

        ilk_obj = None
        if orig_txt:
            ilk_obj = {"tarih": orig_date, "kaynak": f"{law_no} İlk Metin (TBMM)", "metin": format_hist_article_text(orig_txt)}
            ilk_metin_say += 1

        maddeler_out[key] = {"ilk": ilk_obj, "olaylar": olaylar}

    return {
        "v": SCHEMA_VERSION,
        "law_number": law_no,
        "slug": slug,
        "source_sha256": meta.get("content_sha256"),
        "generated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "tbmm": {
            "source": (tbmm_orig or {}).get("source"),
            "guid": (tbmm_orig or {}).get("guid"),
            "kabul_tarihi": orig_date,
            "metin_url": (tbmm_orig or {}).get("metin_url"),
            "detay_url": (tbmm_orig or {}).get("detay_url"),
        } if tbmm_orig else None,
        "ozet": {
            "degisen_madde": len(maddeler_out),
            "degisiklik_sayisi": total_changes,
            "aym_sayisi": total_aym,
            "ilk_metin_var": ilk_metin_say,
        },
        "maddeler": maddeler_out,
    }


def select_canonical_law_dirs(law_numbers: list[str] | None = None) -> list[Path]:
    """Her kanun numarası için en güncel accepted_date'e sahip KANUN dizinini seçer."""
    by_no: dict[str, list[tuple[str, Path]]] = {}
    for meta_path in sorted(LAWS_DIR.glob("*/ustveri.json")):
        try:
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        if meta.get("source_type") != "KANUN":
            continue
        no = str(meta.get("law_number") or "").strip()
        if not no:
            continue
        if law_numbers is not None and no not in law_numbers:
            continue
        acc = date_to_iso(meta.get("accepted_date")) or "0000-00-00"
        by_no.setdefault(no, []).append((acc, meta_path.parent))

    selected: list[Path] = []
    order = law_numbers if law_numbers is not None else sorted(by_no.keys())
    for no in order:
        cands = by_no.get(no)
        if not cands:
            continue
        cands.sort(key=lambda x: x[0], reverse=True)
        selected.append(cands[0][1])
    return selected


def rebuild_tarihce_index() -> dict[str, Any]:
    entries: dict[str, Any] = {}
    for p in sorted(LAWS_DIR.glob("*/tarihce.json")):
        try:
            raw_bytes = p.read_bytes()
            d = json.loads(raw_bytes.decode("utf-8"))
        except (OSError, json.JSONDecodeError, UnicodeDecodeError):
            continue
        tbmm = d.get("tbmm") or {}
        ozet = d.get("ozet") or {}
        entries[p.parent.name] = {
            "law_number": d.get("law_number"),
            "sha256": d.get("source_sha256"),
            "tarihce_sha256": hashlib.sha256(raw_bytes).hexdigest()[:16],
            "tbmm_guid": tbmm.get("guid"),
            "detay_url": tbmm.get("detay_url"),
            "degisen_madde": ozet.get("degisen_madde", 0),
            "aym_sayisi": ozet.get("aym_sayisi", 0),
        }
    return {
        "v": SCHEMA_VERSION,
        "updated_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "count": len(entries),
        "laws": entries,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="TBMM + AYM tarihçe üretici")
    ap.add_argument("--core", action="store_true", help="Temel 56 kanunu üret")
    ap.add_argument("--laws", help="Virgülle ayrılmış kanun numaraları (ör: 5271,5237)")
    ap.add_argument("--mode", choices=("incremental",), help="Eksik/bayat kanunları artırımlı güncelle")
    ap.add_argument("--max-laws", type=int, default=60, help="Artırımlı modda en fazla kanun sayısı")
    ap.add_argument("--delay", type=float, default=0.30, help="HTTP istekleri arası bekleme (sn)")
    ap.add_argument("--cache-dir", default="/tmp/acik-mevzuat-tarihce-cache", help="Repo dışı HTTP önbellek dizini")
    ap.add_argument("--force", action="store_true", help="source_sha256 eşleşse bile yeniden üret")
    args = ap.parse_args(argv)

    fetcher = TarihceFetcher(Path(args.cache_dir), delay=args.delay)

    if args.laws:
        nums = [x.strip() for x in args.laws.split(",") if x.strip()]
        targets = select_canonical_law_dirs(nums)
    elif args.core:
        targets = select_canonical_law_dirs(CORE_LAW_NUMBERS)
    elif args.mode == "incremental":
        all_dirs = select_canonical_law_dirs(None)
        # Prioritize core laws first, then missing/stale others
        core_set = set(CORE_LAW_NUMBERS)
        stale: list[Path] = []
        missing_core: list[Path] = []
        missing_other: list[Path] = []
        for d in all_dirs:
            meta = json.loads((d / "ustveri.json").read_text(encoding="utf-8"))
            tp = d / "tarihce.json"
            if tp.exists():
                try:
                    cur = json.loads(tp.read_text(encoding="utf-8"))
                    if cur.get("source_sha256") != meta.get("content_sha256") or args.force:
                        stale.append(d)
                except (OSError, json.JSONDecodeError):
                    stale.append(d)
            else:
                if str(meta.get("law_number") or "") in core_set:
                    missing_core.append(d)
                else:
                    missing_other.append(d)
        targets = (stale + missing_core + missing_other)[: args.max_laws]
    else:
        ap.error("--core, --laws veya --mode incremental belirtin")
        return 2

    print(f"İşlenecek kanun sayısı: {len(targets)}", flush=True)
    ok = 0
    for i, law_dir in enumerate(targets, 1):
        meta = json.loads((law_dir / "ustveri.json").read_text(encoding="utf-8"))
        out_path = law_dir / "tarihce.json"
        if not args.force and out_path.exists():
            try:
                old = json.loads(out_path.read_text(encoding="utf-8"))
                if old.get("source_sha256") == meta.get("content_sha256"):
                    print(f"[{i}/{len(targets)}] ATLA (güncel): {law_dir.name}", flush=True)
                    ok += 1
                    continue
            except (OSError, json.JSONDecodeError):
                pass
        t0 = time.monotonic()
        print(f"[{i}/{len(targets)}] İŞLENİYOR: {law_dir.name} ...", flush=True)
        try:
            doc = build_history_for_law(law_dir, fetcher)
        except Exception as exc:
            print(f"  HATA: {exc}", file=sys.stderr, flush=True)
            continue
        if doc is None:
            continue
        out_path.write_text(json.dumps(doc, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8")
        oz = doc["ozet"]
        print(
            f"  OK ({time.monotonic() - t0:.1f}s) tbmm={'var' if doc['tbmm'] else 'yok'} "
            f"madde={oz['degisen_madde']} deg={oz['degisiklik_sayisi']} aym={oz['aym_sayisi']} ilk={oz['ilk_metin_var']}",
            flush=True,
        )
        ok += 1

    idx_doc = rebuild_tarihce_index()
    TARIHCE_INDEX_PATH.write_text(json.dumps(idx_doc, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Tamamlandı: {ok}/{len(targets)} · tarihce-indeks.json ({idx_doc['count']} kanun)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
