import importlib.util
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).resolve().parents[1] / "betikler" / "tarihce_uret.py"
SPEC = importlib.util.spec_from_file_location("tarihce_uret", MODULE_PATH)
tu = importlib.util.module_from_spec(SPEC)
assert SPEC and SPEC.loader
SPEC.loader.exec_module(tu)


class TarihceHelpersTest(unittest.TestCase):
    def test_canonical_key(self):
        self.assertEqual(tu.canonical_key("MADDE 247 – (1) ..."), "247")
        self.assertEqual(tu.canonical_key("Ek Madde 1- ..."), "ek1")
        self.assertEqual(tu.canonical_key("Geçici Madde 2 – ..."), "gecici2")
        self.assertEqual(tu.canonical_key("BİRİNCİ MADDE — ..."), "1")
        self.assertIsNone(tu.canonical_key("Madde 1. fıkrası uyarınca"))

    def test_extract_clause_events_distinguishes_khk_and_aym(self):
        sample = (
            "(Değişik: 8/8/2011-KHK-650/27 md.; İptal: Anayasa Mahkemesinin "
            "18/7/2012 tarihli ve E.: 2011/113 K.: 2012/108 sayılı Kararı ile.; "
            "Yeniden düzenleme: 27/6/2013-6494/25 md.)"
        )
        evs = tu.extract_clause_events(sample)
        self.assertEqual(len(evs), 3)
        self.assertEqual(evs[0]["kaynak_tur"], "KHK")
        self.assertEqual(evs[0]["kanun_no"], "650")
        self.assertEqual(evs[1]["tur"], "aym")
        self.assertEqual(evs[1]["esas_no"], "2011/113")
        self.assertEqual(evs[1]["karar_no"], "2012/108")
        self.assertEqual(evs[2]["kaynak_tur"], "KANUN")
        self.assertEqual(evs[2]["kanun_no"], "6494")
        self.assertEqual(evs[2]["kaynak_madde"], "25")

    def test_extract_clause_events_cmk_247_3(self):
        sample = (
            "(3) (İptal fıkra: Anayasa Mahkemesinin 22/3/2023 Tarihli ve E: "
            "2022/145, K: 2023/59 Sayılı Kararı ile.) "
            "(Yeniden Düzenleme:2/3/2024-7499/16 md.) "
            "(Değişik:16/7/2026-7589/16 md.)"
        )
        evs = tu.extract_clause_events(sample)
        self.assertEqual([e["tur"] for e in evs], ["aym", "degisiklik", "degisiklik"])
        self.assertEqual(evs[0]["esas_no"], "2022/145")
        self.assertEqual(evs[1]["kanun_no"], "7499")
        self.assertEqual(evs[1]["tarih"], "2024-03-02")
        self.assertEqual(evs[2]["kanun_no"], "7589")
        self.assertEqual(evs[2]["tarih"], "2026-07-16")

    def test_row_matches_disambiguates_reused_law_numbers(self):
        fetcher = tu.TarihceFetcher(Path("/tmp/test-tarihce-cache-unused"))
        self.assertFalse(fetcher._row_matches("05/07/1934", "Dahiliye Vekâleti", 1982, "İdari Yargılama Usulü Kanunu"))
        self.assertTrue(fetcher._row_matches("06/01/1982", "İdari Yargılama Usulü Kanunu", 1982, "İdari Yargılama Usulü Kanunu"))

    def test_extract_fikra(self):
        art = "MADDE 247. - (1) Birinci.\n(2) İkinci.\n(3) Kaçak sanığın müdafii yoksa barodan istenir.\n(4) Dördüncü."
        self.assertEqual(tu.extract_fikra(art, "3"), "(3) Kaçak sanığın müdafii yoksa barodan istenir.")

    def test_find_amending_article_text(self):
        amending = {
            "15": "MADDE 15- 5237 sayılı Kanunun 100 üncü maddesi değiştirilmiştir.",
            "16": "MADDE 16- 5271 sayılı Kanunun 247 nci maddesinin üçüncü fıkrası yeniden düzenlenmiştir.\n\"(3) Kaçak sanık hakkında...\"",
        }
        km, txt = tu.find_amending_article_text(amending, "5271", "247", "16")
        self.assertEqual(km, "16")
        self.assertIn("247 nci maddesinin", txt)
        # Wrong kaynak_madde falls back to scanning by law_no + target_key
        km2, txt2 = tu.find_amending_article_text(amending, "5271", "247", "99")
        self.assertEqual(km2, "16")
        self.assertIn("247 nci maddesinin", txt2)

    def test_extract_table_events_captures_aym_with_numeric_article(self):
        sample_md = """Madde 1 - Deneme.

KANUNA EK VE DEĞİŞİKLİK GETİREN MEVZUATIN VEYA
ANAYASA MAHKEMESİ TARAFINDAN VERİLEN İPTAL KARARLARININ
YÜRÜRLÜĞE GİRİŞ TARİHLERİNİ GÖSTERİR TABLO

Anayasa Mahkemesinin 26/7/2023 Tarihli ve E: 2023/43, K: 2023/141 Sayılı Kararı

253

18/10/2023

Anayasa Mahkemesinin 24/7/2019 tarihli ve E.:2018/73; K.:2019/65 sayılı Kararı

151, Geçici Madde 5

29/11/2019
"""
        tbl = tu.extract_table_events(sample_md)
        self.assertIn("253", tbl)
        self.assertEqual(tbl["253"][0]["esas_no"], "2023/43")
        self.assertIn("151", tbl)
        self.assertIn("gecici5", tbl)
        self.assertEqual(tbl["gecici5"][0]["esas_no"], "2018/73")

    def test_soft_hyphen_cleaning_and_teselsul_fallback(self):
        self.assertEqual(tu.clean_ws("MAD\u00adDE 24"), "MADDE 24")
        orig = "MADDE 247. - (1) Tanım.\n(2) Duruşma yapılan hâllerde kaçak sanığın müdafii yoksa barodan avukat istenir."
        amend = "MADDE 31- 247 nci maddeye ikinci fıkra eklenmiş ve diğer fıkralar buna göre teselsül ettirilmiştir.\n(2) Kovuşturma şartı."
        txt, src = tu._pick_prior_text_for_aym(
            [("5271 İlk Metin (04/12/2004)", orig), ("5353 sayılı Kanun m. 31 (25/05/2005)", amend)],
            orig,
            "2004-12-04",
            "5271",
            "3",
        )
        self.assertIn("müdafii yoksa", txt)
        self.assertIn("teselsül öncesi", src)

    def test_format_hist_article_text(self):
        raw = (
            "MADDE\n"
            "31- Ceza Muhakemesi Kanununun 247 nci\n"
            "maddesine aşağıdaki fıkra eklenmiştir.\n"
            "(2) Kaçak sanık hakkında kovuşturma yapılabilir.\n"
            "Zorlama amaçlı elkoyma ve\n"
            "teminat belgesi"
        )
        cleaned = tu.format_hist_article_text(raw)
        self.assertIn("MADDE 31- Ceza Muhakemesi Kanununun 247 nci maddesine aşağıdaki fıkra eklenmiştir.", cleaned)
        self.assertIn("(2) Kaçak sanık hakkında kovuşturma yapılabilir.", cleaned)
        self.assertNotIn("Zorlama amaçlı elkoyma", cleaned)

    def test_cmk231_format_and_dangling_bent(self):
        raw = (
            "MADDE 15- 5271 sayılı Kanunun 231 inci maddesinin beş ilâ ondördüncü fıkraları değiştirilmiştir.\n"
            "“(5)\n"
            "Sanığa yüklenen suçtan dolayı yapılan yargılama sonunda...\n"
            "(6)\n"
            "Hükmün açıklanmasının geri bırakılmasına karar verilebilmesi için; a)\n"
            "Sanığın daha önce kasıtlı bir suçtan mahkûm olmamış bulunması, b)\n"
            "Mahkemece yeniden suç işlemeyeceği kanaatine varılması, c)\n"
            "Zararın giderilmesi, gerekir."
        )
        cleaned = tu.format_hist_article_text(raw)
        self.assertIn("“(5) Sanığa yüklenen", cleaned)
        self.assertIn("(6) Hükmün açıklanmasının geri bırakılmasına karar verilebilmesi için;\na) Sanığın", cleaned)
        self.assertIn("\nb) Mahkemece", cleaned)
        self.assertIn("\nc) Zararın giderilmesi, gerekir.", cleaned)

    def test_teselsul_shift_prefers_pre_shift_fikra(self):
        orig = (
            "MADDE 247. - (1) Tanım.\n"
            "(2) Kaçak sanık hakkında kovuşturma yapılabilir.\n"
            "(3) Duruşma yapılan hâllerde kaçak sanığın müdafii yoksa barodan avukat istenir."
        )
        amend = (
            "MADDE 31- 247 nci maddeye aşağıdaki ikinci fıkra eklenmiş ve diğer fıkralar buna göre teselsül ettirilmiştir.\n"
            "(2) Tebligata uymayan şüpheli hakkında ilan yapılır."
        )
        txt, src = tu._pick_prior_text_for_aym(
            [("5271 İlk Metin (04/12/2004)", orig), ("5353 sayılı Kanun m. 31 (25/05/2005)", amend)],
            orig,
            "2004-12-04",
            "5271",
            "3",
        )
        self.assertIn("Kaçak sanık hakkında kovuşturma yapılabilir", txt)
        self.assertNotIn("Duruşma yapılan hâllerde", txt)
        self.assertIn("teselsül öncesi f.2 → f.3", src)


if __name__ == "__main__":
    unittest.main()
