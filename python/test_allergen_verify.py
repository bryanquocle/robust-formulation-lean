"""Tests for python/allergen_verify.py (Phase 9, SPEC.md §13). Standard library only."""
import ast
import itertools
import re
import sys
import tempfile
import unittest
import unicodedata
from pathlib import Path
from types import MappingProxyType

sys.path.insert(0, str(Path(__file__).resolve().parent))
import allergen_verify as av  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "RobustFormulation"
PHASE9_LEAN = ("AllergenGraph.lean", "Phase9Witnesses.lean", "Phase9Regressions.lean")
BANNED = re.compile(r"\b(sorry|admit|native_decide|ofReduceBool)\b")


def canon_text():
    with av.CANON_CSV.open("r", encoding="utf-8", newline="") as h:
        return h.read()


def replace_row(text, sku_id, new_row):
    lines = text.splitlines(keepends=True)
    out = [new_row + "\n" if ln.startswith(sku_id + ",") else ln for ln in lines]
    return "".join(out)


class Isolation(unittest.TestCase):
    def test_allergen_graph_has_zero_imports(self):
        src = (LEAN_DIR / "AllergenGraph.lean").read_text(encoding="utf-8")
        self.assertEqual([ln for ln in src.splitlines() if ln.startswith("import")], [])
        for name in ("SlabCore", "Certificates", "Checker", "FSISLimits", "IngredientBox",
                     "DairyLimits", "CpgLimits", "BioLimits", "Witnesses"):
            self.assertNotRegex(src, r"\b" + name + r"\b", name)

    def test_phase9_lean_imports_are_phase9_only(self):
        w = (LEAN_DIR / "Phase9Witnesses.lean").read_text(encoding="utf-8")
        r = (LEAN_DIR / "Phase9Regressions.lean").read_text(encoding="utf-8")
        self.assertEqual(re.findall(r"^import .*$", w, re.M),
                         ["import RobustFormulation.AllergenGraph"])
        self.assertEqual(re.findall(r"^import .*$", r, re.M),
                         ["import RobustFormulation.Phase9Witnesses"])

    def test_no_banned_constructs_outside_line_comments(self):
        for name in PHASE9_LEAN:
            for i, line in enumerate((LEAN_DIR / name).read_text(encoding="utf-8").splitlines()):
                code = line.split("--", 1)[0]
                self.assertIsNone(BANNED.search(code), f"{name}:{i + 1}: {line}")

    def test_python_module_is_stdlib_only(self):
        tree = ast.parse((ROOT / "python" / "allergen_verify.py").read_text(encoding="utf-8"))
        mods = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                mods.update(a.name.split(".")[0] for a in node.names)
            elif isinstance(node, ast.ImportFrom):
                mods.add((node.module or "").split(".")[0])
        for bad in ("scipy", "numpy", "solve_and_emit", "highspy"):
            self.assertNotIn(bad, mods)
        stdlib = {"__future__", "argparse", "csv", "io", "itertools", "re", "sys",
                  "unicodedata", "dataclasses", "pathlib", "types"}
        self.assertTrue(mods <= stdlib, mods - stdlib)

    def test_ci_runs_this_suite_and_keeps_comment_skip(self):
        ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("python -m unittest python/test_allergen_verify.py", ci)
        self.assertIn("grep -vE '^[^:]+:[0-9]+:[[:space:]]*--'", ci)
        self.assertIn('"$count" -ne 1182', ci)


class Hardening(unittest.TestCase):
    def test_slots_no_dict(self):
        s = av.FROZEN_ALLERGEN_SKUS[0]
        with self.assertRaises(TypeError):
            vars(s)
        with self.assertRaises(Exception):
            s.name = "x"
        r = av.make_run(0, "Line_A", 0, s)
        with self.assertRaises(TypeError):
            vars(r)

    def test_constants_immutable(self):
        for c in (av.CATEGORIES, av.TREE_NUTS, av.FISH, av.SHELLFISH, av.CSV_HEADERS,
                  av.FROZEN_ALLERGEN_SKUS, av.DESIGNATED_LINES):
            self.assertIsInstance(c, tuple)
        for c in (av.SPECIES, av.LEAN_CATEGORY):
            self.assertIsInstance(c, MappingProxyType)
            with self.assertRaises(TypeError):
                c["x"] = 1

    def test_tree_nut_list_is_edition5(self):
        self.assertEqual(len(av.TREE_NUTS), 12)
        self.assertNotIn("coconut", av.TREE_NUTS)
        self.assertEqual(len(av.CATEGORIES), 9)
        self.assertIn("sesame", av.CATEGORIES)

    def test_ag_int(self):
        for bad in (True, False, 1.0, "1", None, -1, b"1"):
            with self.assertRaises(ValueError):
                av._ag_int(bad)
        self.assertEqual(av._ag_int(3), 3)

    def test_ag_seq(self):
        for bad in ("milk", b"milk", None, 5, True, {"a": 1}, MappingProxyType({})):
            with self.assertRaises(ValueError):
                av._ag_seq(bad)
        self.assertEqual(av._ag_seq(x for x in (1, 2)), (1, 2))

    def test_make_run_rejects_bad_inputs(self):
        s = av.FROZEN_ALLERGEN_SKUS[1]
        with self.assertRaises(ValueError):
            av.make_run(True, "Line_A", 0, s)
        with self.assertRaises(ValueError):
            av.make_run(0, "Line_A", 0, s, parents="0")
        with self.assertRaises(ValueError):
            av.make_run(0, "Line_A", 0, s, label="milk")
        with self.assertRaises(ValueError):
            av.make_run(0, " Line_A", 0, s)
        with self.assertRaises(ValueError):
            av.wet_wash(("milk",), 1)

    def test_mirror_rejects_non_run_sequences(self):
        with self.assertRaises(ValueError):
            av.evaluate_schedule("SKU0")
        with self.assertRaises(ValueError):
            av.evaluate_schedule([1, 2])
        with self.assertRaises(ValueError):
            av.evaluate_schedule_with_antichain(True, [], [])


class CsvValidation(unittest.TestCase):
    def test_canonical_matches_frozen(self):
        self.assertEqual(av.load_allergen_skus(), av.FROZEN_ALLERGEN_SKUS)
        self.assertTrue(av.validate_allergen_csv())

    def bad(self, text, msg=None):
        with self.assertRaises(ValueError) as cm:
            av.parse_allergen_csv_text(text)
        if msg:
            self.assertIn(msg, str(cm.exception))

    def test_coconut_rejected_as_tree_nut(self):
        t = replace_row(canon_text(), "SKU0",
                        "SKU0,oat_coconut_bar,tree_nut:coconut,,rolled_oats,peanut,x")
        self.bad(t, "Edition 5")
        t = replace_row(canon_text(), "SKU0", "SKU0,oat_coconut_bar,coconut,,rolled_oats,,x")
        self.bad(t, "not a major food allergen")

    def test_bare_tree_nut_needs_species_in_direct(self):
        self.bad(replace_row(canon_text(), "SKU2", "SKU2,almond_whey_bar,milk;tree_nut,,oats,,x"))

    def test_unknown_tokens(self):
        self.bad(replace_row(canon_text(), "SKU1", "SKU1,milk_whey_bar,mustard,,oats,,x"))
        self.bad(replace_row(canon_text(), "SKU1", "SKU1,milk_whey_bar,fish:carp,,oats,,x"))
        self.bad(replace_row(canon_text(), "SKU1", "SKU1,milk_whey_bar, milk,,oats,,x"))

    def test_headers_and_ragged_rows(self):
        self.bad(canon_text().replace("sku_name", "name", 1))
        self.bad(canon_text() + "SKU7,extra_bar,milk,,oats,,x,surplus\n")

    def test_unicode_hygiene(self):
        for name in ("milk​bar", "milk\x07bar", " ", "́", " milk", "milk\"bar"):
            row = f"SKU1,{name},milk,,oats,,x"
            if '"' in name:
                row = 'SKU1,"milk""bar",milk,,oats,,x'
            self.bad(replace_row(canon_text(), "SKU1", row))

    def test_nfc_duplicate_names(self):
        t = canon_text()
        t = replace_row(t, "SKU1", "SKU1,café_bar,milk,,oats,,x")
        t = replace_row(t, "SKU6", "SKU6,café_bar,milk;egg;wheat,,oats,,x")
        self.bad(t, "duplicate")

    def test_free_from_contradicting_direct(self):
        self.bad(replace_row(canon_text(), "SKU1", "SKU1,milk_whey_bar,milk,,oats,milk,x"))

    def test_free_from_category_expands(self):
        sku0 = av.load_allergen_skus()[0]
        for nut in av.TREE_NUTS:
            self.assertIn(f"tree_nut:{nut}", sku0.free_from)


def frozen():
    return av.FROZEN_ALLERGEN_SKUS


class MirrorBenchmarks(unittest.TestCase):
    def setUp(self):
        self.b = av.benchmarks(frozen())
        self.m = av.sku_map(frozen())

    def test_all_benchmarks(self):
        info = av.verify_benchmarks(frozen())
        self.assertEqual(info["max_antichain_6"], ("SKU2", "SKU3"))
        self.assertEqual(info["max_antichain_7"], ("SKU2", "SKU3", "SKU6"))

    def test_b4_rework_closure(self):
        r2 = self.b["b4"][2]
        eff = av.effective_direct(self.b["b4"], r2)
        for a in self.m["SKU5"].direct:
            self.assertIn(a, eff)

    def test_pal_irrelevant(self):
        plain = (av.make_run(0, "Line_A", 0, self.m["SKU3"]),
                 av.make_run(1, "Line_A", 1, self.m["SKU2"]))
        self.assertEqual(av.evaluate_schedule(plain), av.evaluate_schedule(self.b["b5pal"]))

    def test_label_does_not_excuse_residue(self):
        runs = (av.make_run(0, "Line_A", 0, self.m["SKU3"]),
                av.make_run(1, "Line_A", 1, self.m["SKU2"],
                            label=self.m["SKU2"].direct + (av.W,)))
        self.assertEqual(av.evaluate_schedule(runs), "indeterminate")

    def test_all_720_zero_wash_orders_unsafe(self):
        six = frozen()[:6]
        count = 0
        for order in itertools.permutations(six):
            runs = tuple(av.make_run(i, "Line_A", i, s) for i, s in enumerate(order))
            self.assertFalse(av.check_schedule_safe(runs))
            count += 1
        self.assertEqual(count, 720)

    def test_5040_orders_need_two_greedy_washes(self):
        best = min(av.changeover_wash_count(r) for r in
                   (av.greedy_wash_schedule(o) for o in itertools.permutations(frozen()))
                   if av.check_schedule_safe(r))
        self.assertEqual(best, 2)

    def test_chain_cover_alone_is_not_enough(self):
        """The matching-based chain cover has no safe chain order here (free-from vs below-LOD),
        which is why the solver searches orders."""
        chains = av.min_chain_cover(frozen()[:6])
        self.assertEqual(len(chains), 2)
        safe = False
        for order in itertools.permutations(chains):
            flat = [s for ch in order for s in ch]
            safe = safe or av.check_schedule_safe(av.greedy_wash_schedule(flat))
        self.assertFalse(safe)

    def test_invalid_graphs(self):
        s1 = self.m["SKU1"]
        self.assertEqual(av.evaluate_schedule((av.make_run(0, "Line_A", 0, s1, parents=(0,)),)),
                         "invalid")
        self.assertEqual(av.evaluate_schedule((av.make_run(0, "Line_A", 0, s1),
                                               av.make_run(0, "Line_A", 1, s1))), "invalid")
        self.assertEqual(av.evaluate_schedule((av.make_run(0, "Line_A", 1, s1),
                                               av.make_run(1, "Line_A", 1, s1))), "invalid")

    def test_designated_and_frozen(self):
        s1 = self.m["SKU1"]
        self.assertEqual(av.evaluate_designated_plant_schedule(
            (av.make_run(0, "Line_C", 0, s1),)), "invalid")
        weak = av.SKU("SKU0", "oat_coconut_bar", (), (), ("rolled_oats",), (), False)
        runs = (av.make_run(0, "Line_A", 0, weak),)
        self.assertEqual(av.evaluate_schedule(runs), "verified")
        self.assertEqual(av.evaluate_frozen_allergen_schedule(runs), "invalid")


class Emission(unittest.TestCase):
    def test_byte_identical_regeneration(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "Phase9Witnesses.lean"
            av.emit_phase9(out)
            self.assertEqual(out.read_bytes(), av.WITNESS_PATH.read_bytes())

    def test_provenance_banners(self):
        skus = av.load_allergen_skus()
        self.assertEqual(av.canonical_provenance(av.CANON_CSV, skus), "data/allergen_skus.csv")
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "crlf.csv"
            with p.open("w", encoding="utf-8", newline="") as h:
                h.write(canon_text().replace("\n", "\r\n"))
            banner = av.canonical_provenance(p, av.load_allergen_skus(p))
            self.assertIn("source text differs", banner)
            other = Path(d) / "other.csv"
            with other.open("w", encoding="utf-8", newline="") as h:
                h.write(replace_row(canon_text(), "SKU1", "SKU1,milk_whey_bar,milk,,oats,,x"))
            self.assertIn("CUSTOM CSV",
                          av.canonical_provenance(other, av.load_allergen_skus(other)))

    def test_pre_emit_verification_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "bad.csv"
            with p.open("w", encoding="utf-8", newline="") as h:
                # SKU2 now contains walnut: the K2 antichain collapses.
                h.write(replace_row(canon_text(), "SKU2",
                                    "SKU2,almond_whey_bar,milk;tree_nut:almond;tree_nut:walnut,,"
                                    "rolled_oats,peanut;sesame,x"))
            out = Path(d) / "out.lean"
            with self.assertRaises(AssertionError):
                av.emit_phase9(out, p)
            self.assertFalse(out.exists())

    def test_single_pass_substitution(self):
        text = av.fill_template("a @@x@@ b @@y@@", {"x": "lot_@@y@@", "y": "Y"})
        self.assertEqual(text, "a lot_@@y@@ b Y")
        with self.assertRaises(ValueError):
            av.fill_template("a @@x@@", {"x": "1", "z": "2"})
        with self.assertRaises(ValueError):
            av.fill_template("a @@x@@ @@q@@", {"x": "1"})

    def test_witness_header_and_names(self):
        w = av.WITNESS_PATH.read_text(encoding="utf-8")
        self.assertTrue(w.startswith("-- GENERATED by python/allergen_verify.py --emit-phase9 "
                                     "from data/allergen_skus.csv."))
        for thm in ("B1_chain_zero_wash", "B2_zero_wash_infeasible_all_orders",
                    "B2_one_wash_optimal", "B2_nineBit_false_zero_wash_separation",
                    "B3_one_wash_infeasible_all_orders", "B3_two_wash_optimal",
                    "B4_recall_trap", "B5_cycle_invalid", "B5_unknown_invalid",
                    "B5_pal_indeterminate", "B5_dryBrush_indeterminate",
                    "B5_failed_swab_indeterminate", "B5_rework_free_from_clash",
                    "B6_coconut_not_major", "B7_dedicated_strict", "B7_washed_not_dedicated"):
            self.assertIn(f"theorem {thm}", w)

    def test_lean_str_roundtrip_shapes(self):
        self.assertEqual(av.lean_str('a"b\\c'), '"a\\"b\\\\c"')
        self.assertEqual(av.lean_str("é"), '"\\xe9"')
        self.assertEqual(unicodedata.normalize("NFC", "é"), "é")


if __name__ == "__main__":
    unittest.main()
