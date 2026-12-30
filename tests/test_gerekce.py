import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "betikler"))

import gerekce_uret as gu  # noqa: E402


class TestGerekceUnit(unittest.TestCase):
    def test_normalize_raw_text_strips_soft_hyphens_and_stamps(self):
        raw = (
            "demet 387 /\n"
            "Türkiye Büyük Millet Meclisi (S. Sayısı: 393)\n"
            "— 51 —\n"
            "tamam\u00ad\nlayıcısı ve uygulan-\nması gerekir.\n"
        )
        out = gu.normalize_raw_text(raw, is_pdf=True)
        self.assertNotIn("\u00ad", out)
        self.assertNotIn("demet 387", out)
        self.assertNotIn("51", out)
        self.assertIn("tamamlayıcısı", out)
        self.assertIn("uygulanması", out)

    def test_parse_md_articles_basic_joins_split_headings_and_preserves_lines(self):
        md = (
            "# İŞ KANUNU (No. 4857)\n\n"
            "Madde\n1 -\nBu Kanunun amacı işverenler ile\n"
            "bir iş sözleşmesine dayanarak çalıştırılan\n"
            "işçilerin hak ve sorumluluklarını düzenlemektir.\n\n"
            "Feshin geçerli sebebe dayandırılması\n\n"
            "Madde\n18 -\nOtuz veya daha fazla işçi çalıştıran işyerlerinde\n"
            "işveren geçerli bir sebebe dayanmak zorundadır.\n\n"
            "GEÇİCİ MADDELER\n\n"
            "Madde\n1 -\nGeçici hüküm metnidir.\n"
        )
        arts = gu.parse_md_articles_basic(md)
        self.assertIn("1", arts)
        self.assertIn("18", arts)
        self.assertIn("gecici1", arts)
        self.assertIn("çalıştırılan", arts["1"]["text"])
        self.assertIn("geçerli bir sebebe", arts["18"]["text"])
        self.assertNotEqual(arts["1"]["text"], arts["gecici1"]["text"])

    def test_parse_teselsul_from_report_single_merge_remove(self):
        rep = (
            "Tasarının 243 üncü maddesine yapılan ilave ile hüküm fıkrasının ayakta dinleneceği "
            "hususuna açıklık getirilmiş, maddede redaksiyon yapılmış ve 231 inci madde olarak kabul edilmiştir. "
            "Tasarının 126 ncı maddesi uygulamada gereksiz görülerek metinden çıkarılmıştır. "
            "Tasarının 10 uncu ve 11 inci maddeleri birleştirilmiş ve 10 uncu madde olarak kabul edilmiştir."
        )
        t2k, removed, notes = gu.parse_teselsul_from_report(rep)
        self.assertEqual(t2k.get("243"), "231")
        self.assertIn("126", removed)
        self.assertEqual(t2k.get("10"), "10")
        self.assertIn("11", removed)
        self.assertIn("243", notes)

    def test_align_articles_by_content_handles_shifted_numbers(self):
        src = {
            "1": {"title": "Kapsam", "text": "Bu kanun ceza muhakemesinin kurallarini belirler ve uygular."},
            "2": {"title": "Arama", "text": "Supheli veya sanigin konutunda hakim karari ile arama yapilir."},
            "3": {"title": "Hukum", "text": "Durusma sonunda hukum fikrasi tutanaga gecirilir ve aciklanir."},
        }
        tgt = {
            "1": {"title": "Kapsam", "text": "Bu kanun ceza muhakemesinin kurallarini belirler ve uygular."},
            "2": {"title": "Hukum", "text": "Durusma sonunda hukum fikrasi tutanaga gecirilir ve aciklanir."},
        }
        mapping = gu.align_articles_by_content(src, tgt, {}, set())
        self.assertEqual(mapping.get("1"), "1")
        self.assertEqual(mapping.get("3"), "2")
        self.assertNotIn("2", mapping)


class TestGerekceDataset(unittest.TestCase):
    def _load(self, slug: str) -> dict:
        p = ROOT / "kanunlar" / slug / "gerekce.json"
        self.assertTrue(p.exists(), f"{p} eksik")
        return json.loads(p.read_text(encoding="utf-8"))

    def test_index_schema_and_no_soft_hyphens(self):
        idx_path = ROOT / "gerekce-indeks.json"
        self.assertTrue(idx_path.exists())
        idx = json.loads(idx_path.read_text(encoding="utf-8"))
        self.assertEqual(idx.get("v"), 1)
        self.assertGreaterEqual(idx.get("count", 0), 7)
        self.assertEqual(idx["count"], len(idx["laws"]))
        for slug, info in idx["laws"].items():
            self.assertEqual(len(info["gerekce_sha256"]), 16)
            p = ROOT / "kanunlar" / slug / "gerekce.json"
            self.assertTrue(p.exists())
            raw = p.read_text(encoding="utf-8")
            self.assertNotIn("\u00ad", raw, f"Soft hyphen kaldı: {slug}")

    def test_flagship_codes_accuracy(self):
        tck = self._load("5237-turk-ceza-kanunu")
        self.assertTrue(tck["genel_gerekce"])
        self.assertIn("öldürme", tck["maddeler"]["81"]["metin"].lower())
        self.assertIn("örgüt", tck["maddeler"]["220"]["metin"].lower())
        self.assertIn("türklüğ", tck["maddeler"]["301"]["metin"].lower())

        cmk = self._load("5271-ceza-muhakemesi-kanunu")
        self.assertTrue(cmk["genel_gerekce"])
        self.assertIn("hükmün", cmk["maddeler"]["231"]["metin"].lower())
        self.assertEqual(cmk["maddeler"]["231"].get("tasari_madde"), "243")
        self.assertFalse(cmk["maddeler"]["231"]["metin"].lstrip().startswith("-"))
        if "100" in cmk["maddeler"]:
            self.assertIn("tutuklama", cmk["maddeler"]["100"]["metin"].lower())

        tmk = self._load("4721-turk-medeni-kanunu")
        self.assertGreaterEqual(len(tmk["maddeler"]), 900)
        self.assertIn("1", tmk["maddeler"])
        self.assertIn("tüzel kişilik", tmk["maddeler"]["47"]["metin"].lower())

        tbk = self._load("6098-turk-borclar-kanunu")
        self.assertIn("sözleşmenin kurulması", tbk["maddeler"]["1"]["metin"].lower())
        self.assertIn("haksız fiil", tbk["maddeler"]["49"]["metin"].lower())

        hmk = self._load("6100-hukuk-muhakemeleri-kanunu")
        self.assertIn("görev", hmk["maddeler"]["1"]["metin"].lower())
        self.assertIn("belirsiz alacak", hmk["maddeler"]["107"]["metin"].lower())
        self.assertNotIn("demet 387", hmk["maddeler"]["1"]["metin"].lower())

        kvkk = self._load("6698-kisisel-verilerin-korunmasi-kanunu")
        self.assertIn("açık rıza", kvkk["maddeler"]["5"]["metin"].lower())

        isk = self._load("4857-is-kanunu")
        self.assertGreaterEqual(len(isk["maddeler"]), 80)
        self.assertIn("1", isk["maddeler"])


if __name__ == "__main__":
    unittest.main()
