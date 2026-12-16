"""Tests for python/allergen_verify.py (Phase 9, SPEC.md §13). Standard library only."""
import ast
import itertools
import re
import sys
import tempfile
import unittest
import unicodedata
from dataclasses import replace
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
        """WR-10/WR-11: CI runs the lexer-aware scan (comments and strings skipped), the Lean
        environment axiom audit with set equality, and the attack manifest; no fixed count."""
        ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
        self.assertIn("python -m unittest python/test_allergen_verify.py", ci)
        for step in ("python scripts/ci_audit.py scan", "python scripts/ci_audit.py axioms",
                     "python scripts/ci_audit.py attacks", "python -m unittest python/test_ci_audit.py"):
            self.assertIn(step, ci)
        self.assertNotIn("-ne 1246", ci)
        self.assertNotRegex(ci, r'"\$count" -ne \d+')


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


# ---------------------------------------------------------------------------------------------
# Gate 3 remediation (P9-01..P9-12, P9-G01..P9-G03)
# ---------------------------------------------------------------------------------------------

S = av.FROZEN_ALLERGEN_SKUS
A, B = "Line_A", "Line_B"
V, I, X = "verified", "indeterminate", "invalid"


def grun(i, j, line=A, **kw):
    return av.make_run(i, line, i, S[j], **kw)


class Gate3Hardening(unittest.TestCase):
    """P9-02, P9-08, P9-12: constructors, cleaning records, boundaries, iterables."""

    def test_direct_constructor_attacks(self):
        r = grun(0, 1)
        for kw in (dict(run_id=True), dict(position=False), dict(rank=True), dict(run_id=-1),
                   dict(position=-1), dict(rank=-1), dict(parents=(False,)),
                   dict(parents="0"), dict(label="milk"), dict(pal=("coconut",)),
                   dict(line=" Line_A"), dict(sku="SKU1"),
                   dict(cleaning=["wet_wash", (av.W,), True]),
                   dict(cleaning=("wet_wash", av.W, True)),
                   dict(cleaning=("wet_wash", (av.W,), "false")),
                   dict(cleaning=("wet_wash", (av.W,), 1)),
                   dict(cleaning=("wet_wash",)), dict(cleaning=("mop",))):
            with self.assertRaises(ValueError, msg=str(kw)):
                replace(r, **kw)
        for kw in (dict(name=chr(160)), dict(name=" padded"), dict(unknown=0),
                   dict(direct="milk"), dict(non_major=("peanut",)), dict(free_from=("nut",))):
            with self.assertRaises(ValueError, msg=str(kw)):
                replace(S[1], **kw)

    def test_iterator_parents_materialized(self):
        parent = grun(0, 5)
        child = grun(1, 2, B, rank=1, parents=(0,))
        alt = replace(child, parents=iter([0]))
        self.assertEqual(alt.parents, (0,))
        for ev in (av.evaluate_schedule, av.evaluate_designated_plant_schedule,
                   av.evaluate_frozen_allergen_schedule):
            self.assertEqual(ev([parent, child]), I)
            self.assertEqual(ev([parent, alt]), I)
            self.assertEqual(ev(iter([parent, child])), I)

    def test_object_new_bypass_raises_value_error(self):
        ghost = object.__new__(av.Run)
        ghost_sku = object.__new__(av.SKU)
        for call in (lambda: av.evaluate_schedule([ghost]),
                     lambda: av.check_schedule_safe((ghost,)),
                     lambda: av.lean_run(ghost, {}),
                     lambda: av.lean_sku(ghost_sku),
                     lambda: av.make_run(0, A, 0, ghost_sku),
                     lambda: av.check_covers_catalog([ghost_sku], [])):
            with self.assertRaises(ValueError):
                call()

    def test_cleaning_validator_everywhere(self):
        bad = ("wet_wash", (av.W,), "false")
        for call in (lambda: av.is_effective_wash(bad), lambda: av.lean_cleaning(bad),
                     lambda: av.is_effective_wash(["none"]), lambda: av.wet_wash(av.W, True)):
            with self.assertRaises(ValueError):
                call()
        self.assertTrue(av.is_effective_wash(av.wet_wash((av.W,), True)))
        self.assertEqual(av.lean_cleaning(av.wet_wash((), False)), "(.validatedWetWash [] false)")

    def test_generators_match_tuples_on_every_entry_point(self):
        bm = av.benchmarks(S)
        three = bm["b4"]
        g = lambda xs: (x for x in xs)  # noqa: E731
        self.assertEqual(av.effective_direct(g(three), three[-1]),
                         av.effective_direct(three, three[-1]))
        self.assertIn("sesame", av.effective_direct(g(three), three[-1]))
        for f in (av.check_rework_graph_valid, av.check_schedule_inputs_valid,
                  av.check_schedule_safe, av.evaluate_schedule, av.check_strict_dedicated_safe,
                  av.check_designated_inputs, av.evaluate_designated_plant_schedule,
                  av.check_frozen_allergen_schedule, av.evaluate_frozen_allergen_schedule,
                  av.check_nine_bit_line, av.changeover_wash_count, av.check_single_line,
                  av.check_same_line_rework_causal, av.check_line_b_allergen_free):
            for key in ("b1", "b2opt", "b4", "b5cycle", "b7milk"):
                self.assertEqual(f(g(bm[key])), f(bm[key]), (f.__name__, key))
        self.assertEqual(av.evaluate_schedule_with_antichain(1, g(bm["b2opt"]), g(bm["K2"])), V)
        self.assertEqual(av.check_line_from(g(three), av.EMPTY_STATE, g(three)),
                         av.check_line_from(three, av.EMPTY_STATE, three))
        self.assertEqual(av.verify_benchmarks(g(S)), av.verify_benchmarks(S))
        self.assertEqual(dict(av.sku_map(g(S))), dict(av.sku_map(S)))
        self.assertEqual(av.greedy_wash_schedule(g(S[:3])), av.greedy_wash_schedule(S[:3]))
        self.assertEqual(av.optimal_single_line_schedule(g(S[:6])),
                         av.optimal_single_line_schedule(S[:6]))

    def test_frozen_catalog_pin(self):
        self.assertTrue(av.check_is_frozen_catalog(S))
        self.assertTrue(av.check_is_frozen_catalog(iter(S)))
        renamed = (S[0], replace(S[1], name="changed_name")) + S[2:]
        self.assertFalse(av.check_is_frozen_catalog(renamed))
        with self.assertRaises(ValueError):
            av.benchmarks(S[:6])
        with self.assertRaises(ValueError):
            av.verify_benchmarks(S[1:] + S[:1])
        info = av.verify_benchmarks(renamed)  # Tier 2 holds, Tier 3 must be invalid
        self.assertEqual(info["max_antichain_6"], ("SKU2", "SKU3"))
        r = av.make_run(0, A, 0, renamed[1])
        self.assertEqual(av.evaluate_frozen_allergen_schedule([r]), X)
        self.assertFalse(av.check_frozen_allergen_schedule([r]))
        self.assertTrue(av.check_frozen_allergen_schedule([grun(0, 1)]))

    def test_custom_catalog_emits_with_custom_banner(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "renamed.csv"
            with p.open("w", encoding="utf-8", newline="") as h:
                h.write(canon_text().replace("milk_whey_bar", "changed_name", 1))
            out = Path(d) / "out.lean"
            text = av.emit_phase9(out, p)
            self.assertIn("CUSTOM CSV, differs from FROZEN_ALLERGEN_SKUS", text)


class Gate3NonMajorScreen(unittest.TestCase):
    """P9-10: exact-token screen on non_major_ingredients (derivatives stay TCB)."""

    def test_major_tokens_rejected(self):
        for bad in ("peanut", "Peanut", "soy_lecithin", "almond-flour", "tree nut pieces",
                    "crustacean:shellfish", "brazil_nut_butter", "pine_nut", "sesame_seeds",
                    "japanese-walnut", "filbert", "soya", "egg", "wheat_flour", "fish_sauce",
                    "shellfish_stock", "whole_milk_powder", "macadamia"):
            with self.assertRaises(ValueError, msg=bad):
                av._ag_non_major((bad,))
            with self.assertRaises(ValueError, msg=bad):
                av.make_sku("X", "x", (), non_major=(bad,))

    def test_non_major_names_accepted(self):
        ok = ("shredded_coconut", "rolled_oats", "eggplant", "nutmeg", "buckwheat",
              "sodium_caseinate", "whey", "tahini", "ovalbumin")
        self.assertEqual(av._ag_non_major(iter(ok)), ok)
        self.assertIn("shredded_coconut", S[0].non_major)

    def test_csv_rejects_major_token_in_non_major(self):
        with self.assertRaises(ValueError):
            av.parse_allergen_csv_text(canon_text().replace("rolled_oats", "peanut", 1))

    def test_tcb_documented(self):
        doc = av.__doc__
        for phrase in ("sodium_caseinate", "Seafood List", "321(qq)(2)"):
            self.assertIn(phrase, doc)


class Gate3Engine(unittest.TestCase):
    """P9-01, P9-03, P9-04, P9-05, P9-06, P9-09, P9-11, P9-G01..G03 mirror verdicts."""

    def test_same_line_causal_rework(self):
        F = av.evaluate_frozen_allergen_schedule
        self.assertEqual(F([grun(0, 1, parents=(1,), rank=1), grun(1, 1)]), X)
        loop = [grun(0, 1, parents=(3,), rank=1), grun(1, 1), grun(2, 1, B, parents=(1,), rank=1),
                grun(3, 1, B)]
        self.assertNotEqual(F(loop), V)
        self.assertEqual(av.evaluate_schedule(
            [av.make_run(0, A, 5, S[1]), av.make_run(1, B, 0, S[1], parents=(0,), rank=1)]), V)

    def test_duplicate_parents_and_diamond_closure(self):
        parent = grun(0, 5)
        child = grun(1, 2, B, rank=1, parents=(0,))
        dup = replace(child, parents=(0, 0))
        self.assertFalse(av.check_rework_graph_valid([parent, dup]))
        self.assertEqual(av.evaluate_schedule([parent, dup]), X)
        self.assertEqual(set(av.effective_direct([parent, dup], dup)),
                         set(S[5].direct) | set(S[2].direct))
        self.assertEqual(len(av.effective_direct([parent, dup], dup)),
                         len(set(av.effective_direct([parent, dup], dup))))
        # Depth-15 duplicate-parent chain (invalid) and a valid depth-15 diamond DAG: no blowup.
        s1 = S[1]
        chain = [av.make_run(0, A, 0, s1)] + [
            av.make_run(k, A, k, s1, parents=(k - 1, k - 1), rank=k) for k in range(1, 16)]
        self.assertEqual(av.evaluate_schedule(chain), X)
        self.assertEqual(av.effective_direct(chain, chain[-1]), ("milk",))
        diamond = [av.make_run(0, A, 0, s1), av.make_run(1, A, 1, s1)]
        for layer in range(1, 16):
            for j in (0, 1):
                rid = 2 * layer + j
                diamond.append(av.make_run(rid, A, rid, s1,
                                           parents=(2 * layer - 2, 2 * layer - 1), rank=layer))
        self.assertTrue(av.check_rework_graph_valid(diamond))
        self.assertEqual(av.evaluate_schedule(diamond), V)

    def test_antichain_preconditions(self):
        ab = [grun(0, 2), grun(1, 3, B)]
        K = (S[2].direct, S[3].direct)
        self.assertEqual(av.evaluate_schedule_with_antichain(0, ab, K), X)
        self.assertEqual(av.evaluate_schedule_with_antichain(0, [grun(0, 2)],
                                                             (S[2].direct, S[2].direct)), X)
        bm = av.benchmarks(S)
        self.assertEqual(av.evaluate_schedule_with_antichain(0, bm["catalog6"], bm["K2"]),
                         "infeasible")

    def test_label_consistency(self):
        E = av.evaluate_schedule
        self.assertEqual(E([grun(0, 1, pal=("milk",))]), I)
        self.assertEqual(E([grun(0, 0, pal=("peanut",))]), I)
        self.assertEqual(E([grun(0, 0, label=("peanut",))]), I)
        cc = av.make_sku("CC", "milk_lot_sesame_cc", ("milk",), supplier_cc=("sesame",))
        self.assertEqual(E([av.make_run(0, A, 0, cc)]), I)
        self.assertEqual(E([av.make_run(0, A, 0, cc, pal=("sesame",))]), V)
        runs = [grun(0, 3), grun(1, 2)]
        st = av.after_run(runs, av.EMPTY_STATE, runs[0])
        self.assertEqual(av.check_cross_contact_safe(runs, st, runs[1]),
                         av.check_cross_contact_safe(runs, st, replace(runs[1], pal=(av.W,))))
        self.assertEqual(av.check_cross_contact_safe(runs, st, runs[1]),
                         av.check_cross_contact_safe(runs, st,
                                                     replace(runs[1], label=S[2].direct + (av.W,))))

    def test_strict_dedicated_and_line_b(self):
        bm = av.benchmarks(S)
        ded = bm["b7dedicated"]
        forged = av.make_run(0, B, 0, S[5], av.DEDICATED)
        self.assertTrue(av.check_strict_dedicated_free(ded, ded[0]))
        self.assertFalse(av.check_strict_dedicated_free(ded, forged))
        self.assertIsNone(av.run_state_before(ded, forged))
        self.assertFalse(av.check_strict_dedicated_free(bm["b5unknown"], bm["b5unknown"][0]))
        self.assertFalse(av.check_strict_dedicated_free(bm["b5cycle"], bm["b5cycle"][0]))
        for ev in (av.evaluate_designated_plant_schedule, av.evaluate_frozen_allergen_schedule):
            self.assertEqual(ev([grun(0, 5, B)]), I)
            self.assertEqual(ev([grun(0, 1, B), grun(1, 1, B)]), I)
            self.assertEqual(ev(ded), V)

    def test_shift_chaining(self):
        ctx = [grun(0, 3), grun(1, 2)]
        st = av.final_line_state(ctx, av.EMPTY_STATE, ctx[:1])
        self.assertIn(av.W, st[0])
        self.assertTrue(av.check_line_from(ctx, av.EMPTY_STATE, ctx[1:]))
        self.assertFalse(av.check_line_from(ctx, st, ctx[1:]))
        self.assertEqual(av.evaluate_line_schedule_from(ctx, av.EMPTY_STATE, A), I)
        self.assertEqual(av.evaluate_line_schedule_from(ctx[1:], st, A), I)
        self.assertEqual(av.evaluate_line_schedule_from(ctx[1:], av.EMPTY_STATE, A), V)
        with self.assertRaises(ValueError):
            av.evaluate_line_schedule_from(ctx, ((), (), False), A)

    def test_possible_cross_contact_carry_over(self):
        E = av.evaluate_schedule
        cc = av.make_sku("CC", "milk_lot_sesame_cc", ("milk",), supplier_cc=("sesame",))
        plain = av.make_sku("P", "plain_milk_bar", ("milk",))
        r0 = av.make_run(0, A, 0, cc, pal=("sesame",))
        wash = av.wet_wash(("sesame",), True)
        self.assertEqual(E([r0, grun(1, 1)]), I)
        self.assertEqual(E([r0, grun(1, 1, cleaning=av.DRY_BRUSH)]), I)
        self.assertEqual(E([r0, av.make_run(1, A, 1, plain)]), I)
        self.assertEqual(E([r0, av.make_run(1, A, 1, plain, pal=("sesame",))]), V)
        self.assertEqual(E([r0, grun(1, 1, cleaning=wash)]), I)
        self.assertEqual(E([r0, av.make_run(1, A, 1, plain, wash)]), V)
        st = av.step_cleaning(av.after_run([r0], av.EMPTY_STATE, r0), wash)
        self.assertEqual(st[1], ())
        self.assertIn("sesame", st[2])

    def test_b4_isolated_control(self):
        ses = av.make_sku("S", "sesame_paste_lot", ("sesame",))
        milk = av.make_sku("M", "milk_lot", ("milk",))
        almond = av.make_sku("A", "almond_lot", ("tree_nut:almond",))

        def iso(label):
            return [av.make_run(0, A, 0, ses),
                    av.make_run(1, A, 1, milk, label=("milk", "sesame"), parents=(0,), rank=1),
                    av.make_run(2, A, 2, almond, label=label, parents=(1,), rank=2)]

        fail = iso(("tree_nut:almond", "milk"))
        self.assertEqual(av.evaluate_schedule(fail), I)
        self.assertIn("sesame", av.effective_direct(fail, fail[2]))
        self.assertEqual(set(av.effective_direct(fail, fail[2])) - set(fail[2].label), {"sesame"})
        self.assertEqual(av.evaluate_schedule(iso(("tree_nut:almond", "milk", "sesame"))), V)

    def test_covers_catalog(self):
        bm = av.benchmarks(S)
        self.assertTrue(av.check_covers_catalog((S[0], S[1], S[2], S[4], S[5]), bm["b1"]))
        self.assertTrue(av.check_covers_catalog(S[:6], bm["b2opt"]))
        self.assertTrue(av.check_covers_catalog(S, bm["b3opt"]))
        self.assertTrue(av.check_schedule_safe([]))
        self.assertFalse(av.check_covers_catalog(S, []))


class Gate3R01ScopedPal(unittest.TestCase):
    """P9-GATE3-R01: "may contain" is required only for unresolved possible exposure."""

    def setUp(self):
        self.sc = av.make_sku("SC", "plain_lot_sesame_cc", (), supplier_cc=("sesame",))
        self.src = av.make_run(0, A, 0, self.sc, pal=("sesame",))
        self.plain = av.make_sku("P", "plain_milk_bar", ("milk",))

    def test_case_a_carryover_overlap(self):
        E = av.evaluate_schedule
        self.assertEqual(E([self.src, grun(1, 5)]), V)
        self.assertEqual(E([self.src, grun(1, 5, pal=("sesame",))]), I)
        self.assertEqual(E(iter([self.src, grun(1, 5)])), V)

    def test_case_b_single_run_overlap(self):
        both = av.make_sku("SB", "sesame_lot_sesame_cc", ("sesame",), supplier_cc=("sesame",))
        self.assertEqual(av.evaluate_schedule([av.make_run(0, A, 0, both)]), V)
        self.assertEqual(av.evaluate_schedule([av.make_run(0, A, 0, both, pal=("sesame",))]), I)
        r = av.make_run(0, A, 0, both)
        self.assertEqual(av.unresolved_supplier_cc([r], r), ())

    def test_case_c_cross_line_rework_overlap(self):
        child = av.make_run(1, "Line_C", 0, S[5], parents=(0,), rank=1)
        self.assertEqual(av.evaluate_schedule([self.src, child]), V)
        self.assertEqual(av.evaluate_schedule([self.src, replace(child, pal=("sesame",))]), I)

    def test_non_overlap_control(self):
        E = av.evaluate_schedule
        self.assertEqual(E([self.src, av.make_run(1, A, 1, self.plain)]), I)
        self.assertEqual(E([self.src, av.make_run(1, A, 1, self.plain, pal=("sesame",))]), V)
        for pal in ((), ("sesame",), ("sesame", "peanut")):
            self.assertEqual(E([self.src, grun(1, 1, pal=pal)]), I)
        st = av.after_run([self.src], av.EMPTY_STATE, self.src)
        r1 = av.make_run(1, A, 1, self.plain)
        self.assertEqual(av.unresolved_possible_exposure([self.src, r1], st, r1), ("sesame",))

    def test_mixed_overlap(self):
        sp = av.make_sku("SP", "plain_lot_sesame_peanut_cc", (), supplier_cc=("sesame", "peanut"))
        ms = av.make_sku("MS", "milk_sesame_bar", ("milk", "sesame"))
        src = av.make_run(0, A, 0, sp, pal=("sesame", "peanut"))
        E = av.evaluate_schedule
        self.assertEqual(E([src, av.make_run(1, A, 1, ms)]), I)
        self.assertEqual(E([src, av.make_run(1, A, 1, ms, pal=("peanut",))]), V)
        self.assertEqual(E([src, av.make_run(1, A, 1, ms, pal=("sesame", "peanut"))]), I)

    def test_canonical_labeling_never_deadlocks(self):
        """Mirror of `runCompliant_pal_witness` on every benchmark run that is cross-contact safe."""
        bm = av.benchmarks(S)
        extra = {"r01a": (self.src, grun(1, 5)),
                 "r01c": (self.src, av.make_run(1, "Line_C", 0, S[5], parents=(0,), rank=1))}
        checked = 0
        for key, runs in list(bm.items()) + list(extra.items()):
            if key in ("K2", "K3"):
                continue
            for ln in {r.line for r in runs}:
                st = av.EMPTY_STATE
                for r in av.line_runs(runs, ln):
                    st1 = av.step_cleaning(st, r.cleaning)
                    if av.check_cross_contact_safe(runs, st1, r):
                        w = replace(r, label=av.effective_direct(runs, r),
                                    pal=av.unresolved_possible_exposure(runs, st1, r))
                        self.assertTrue(av.check_run_compliant(runs, st1, w), (key, r.run_id))
                        checked += 1
                    st = av.after_run(runs, st1, r)
        self.assertGreater(checked, 20)


def lean_check_many(texts):
    """Compile generated Lean modules (with any appended checks) under `lake env lean`, in
    parallel. Returns `[(returncode, output)]` in input order."""
    import shutil
    import subprocess
    lake = shutil.which("lake")
    if lake is None:
        raise AssertionError("lake not found on PATH: run `lake build` first (CI installs it)")
    with tempfile.TemporaryDirectory() as td:
        procs = []
        for i, text in enumerate(texts):
            f = Path(td) / f"Custom{i}.lean"
            f.write_bytes(text.encode("utf-8"))
            procs.append(subprocess.Popen([lake, "env", "lean", str(f)], cwd=str(ROOT),
                                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
        out = []
        for p in procs:
            data, _ = p.communicate(timeout=1800)
            out.append((p.returncode, data.decode("utf-8", "replace")))
        return out


class WR06WR07Phase9CustomEmit(unittest.TestCase):
    """WR-06 (doc comments) and WR-07 Option A (Frozen bound to `canonicalSkus7`)."""

    USED = ('SKU1,trial/-lot,milk,,rolled_oats;honey,tree_nut;peanut;sesame,'
            '"renamed used row"')
    UNUSED = ('SKU6,a-/b`c,milk;egg;wheat,,cane_sugar;vanilla,tree_nut;peanut;sesame,'
              '"renamed row unused by B1"')

    def test_doc_safe(self):
        self.assertEqual(av._lean_doc_safe("oat_coconut_bar"), "oat_coconut_bar")
        for raw in ("trial/-lot", "a-/b", "x`y", "a---b", "/-/", "-- x", "a\nb"):
            safe = av._lean_doc_safe(raw)
            for bad in ("/-", "-/", "--", "`", "\n"):
                self.assertNotIn(bad, safe, raw)

    def test_canonical_output_unchanged(self):
        text = av.render_witnesses()
        self.assertNotIn("canonicalSkus7", text)
        self.assertNotIn("CustomAllergenSchedule", text)

    def render_custom(self, row_id, row):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "custom.csv"
            p.write_bytes(replace_row(canon_text(), row_id, row).encode("utf-8"))
            text = av.render_witnesses(p)
            skus = av.load_allergen_skus(p)
        bm = av.benchmarks(skus)
        return text, skus, bm

    def test_custom_emits_compile_and_match_python(self):
        cases = []
        for row_id, row, name, b1, b3 in (("SKU1", self.USED, "trial/-lot", X, X),
                                         ("SKU6", self.UNUSED, "a-/b`c", V, X)):
            text, skus, bm = self.render_custom(row_id, row)
            self.assertIn("CUSTOM CSV", text.splitlines()[0])
            self.assertIn("def canonicalSkus7", text)
            self.assertEqual(av.evaluate_frozen_allergen_schedule(bm["b1"]), b1)
            self.assertEqual(av.evaluate_frozen_allergen_schedule(bm["b3opt"]), b3)
            self.assertEqual(av.evaluate_designated_plant_schedule(bm["b1"]), V)
            idx = int(row_id[3:])
            cases.append(text + (
                "\nopen RobustFormulation.AllergenGraph RobustFormulation.Phase9Witnesses in\n"
                f"example : sku{idx}.name = {av.lean_str(name)} := rfl\n"
                "open RobustFormulation.AllergenGraph RobustFormulation.Phase9Witnesses in\n"
                f"example : evaluateFrozenAllergenSchedule b1Runs = .{b1} ∧\n"
                f"    evaluateFrozenAllergenSchedule b3Opt = .{b3} ∧\n"
                "    evaluateCustomAllergenSchedule b1Runs = .verified ∧\n"
                "    evaluateCustomAllergenSchedule b3Opt = .verified := by decide +kernel\n"))
        for code, out in lean_check_many(cases):
            self.assertEqual(code, 0, out[-3000:])


class WR08GreedyPal(unittest.TestCase):
    """WR-08: the greedy planner labels unresolved possible exposure with "may contain"."""

    def oats(self, **kw):
        base = dict(sku_id="cc", name="oats", direct=(), supplier_cc=("sesame",), non_major=(),
                    free_from=(), unknown=False)
        base.update(kw)
        return av.SKU(**base)

    def test_single_oats_zero_wash_verified(self):
        z = self.oats()
        best = av.optimal_single_line_schedule([z])
        self.assertIsNotNone(best)
        self.assertEqual(best[0].pal, ("sesame",))
        self.assertEqual(best[0].label, ())
        self.assertEqual(av.changeover_wash_count(best), 0)
        self.assertEqual(av.evaluate_designated_plant_schedule(best), "verified")
        for mk in (tuple, iter, lambda xs: (x for x in xs)):
            self.assertEqual(av.optimal_single_line_schedule(mk([z])), best)

    def test_carried_possible_exposure_is_labeled(self):
        z, plain = self.oats(), self.oats(sku_id="p", name="plain", supplier_cc=())
        runs = av.greedy_wash_schedule([z, plain])
        self.assertEqual([r.pal for r in runs], [("sesame",), ("sesame",)])
        self.assertEqual(av.changeover_wash_count(runs), 0)
        self.assertEqual(av.evaluate_designated_plant_schedule(runs), "verified")

    def test_downstream_sesame_free_claim_fails_safely(self):
        z = self.oats()
        free = self.oats(sku_id="f", name="free", supplier_cc=(), free_from=("sesame",))
        runs = av.greedy_wash_schedule([z, free])
        self.assertTrue(av.is_effective_wash(runs[1].cleaning))
        self.assertNotEqual(av.evaluate_designated_plant_schedule(runs), "verified")
        best = av.optimal_single_line_schedule([z, free])
        self.assertIsNotNone(best)
        self.assertEqual([r.sku.sku_id for r in best], ["f", "cc"])
        self.assertEqual(av.evaluate_designated_plant_schedule(best), "verified")

    def test_impossible_claim_returns_none(self):
        bad = self.oats(sku_id="m", name="milk", direct=("milk",), supplier_cc=(),
                        free_from=("milk",))
        self.assertIsNone(av.optimal_single_line_schedule([bad]))
        self.assertIn("not a proof of infeasibility", av.optimal_single_line_schedule.__doc__)

    def test_frozen_benchmarks_unchanged(self):
        sk = av.FROZEN_ALLERGEN_SKUS
        for order in itertools.permutations(sk[:4]):
            for r in av.greedy_wash_schedule(order):
                self.assertEqual(r.pal, ())
                self.assertEqual(r.label, r.sku.direct)


class WR09LabelPolicy(unittest.TestCase):
    """WR-09 (Bryan Decision 1): "Contains" and "may contain" are disjoint, and "Contains"
    names only effective direct allergens."""

    def setUp(self):
        self.sku0 = av.FROZEN_ALLERGEN_SKUS[0]
        self.assertEqual(self.sku0.direct, ())

    def run_(self, label, pal):
        return av.make_run(0, "Line_B", 0, self.sku0, av.DEDICATED, label=label, pal=pal)

    def test_overlap_indeterminate(self):
        r = self.run_(("milk",), ("milk",))
        self.assertFalse(av.check_label_consistent([r], r))
        for ev in (av.evaluate_schedule, av.evaluate_designated_plant_schedule,
                   av.evaluate_frozen_allergen_schedule):
            self.assertEqual(ev([r]), "indeterminate")

    def test_ghost_label_indeterminate(self):
        r = self.run_(("milk",), ())
        self.assertFalse(av.check_label_consistent([r], r))
        for ev in (av.evaluate_schedule, av.evaluate_designated_plant_schedule,
                   av.evaluate_frozen_allergen_schedule):
            self.assertEqual(ev([r]), "indeterminate")

    def test_exact_label_verified_and_cc_independent(self):
        ok = self.run_((), ())
        self.assertTrue(av.check_label_consistent([ok], ok))
        self.assertEqual(av.evaluate_frozen_allergen_schedule([ok]), "verified")
        st = av.EMPTY_STATE
        for r in (self.run_(("milk",), ("milk",)), self.run_(("milk",), ())):
            self.assertEqual(av.check_cross_contact_safe([r], st, r),
                             av.check_cross_contact_safe([ok], st, ok))

    def test_benchmarks_label_equals_direct(self):
        swept = 0
        for name, runs in av.benchmarks(av.FROZEN_ALLERGEN_SKUS).items():
            if not (all(isinstance(r, av.Run) for r in runs) and av.check_rework_graph_valid(runs)):
                continue
            if av.evaluate_schedule(runs) == "verified":
                swept += 1
                for r in runs:
                    self.assertEqual(set(r.label), set(av.effective_direct(runs, r)), name)
                    self.assertFalse(set(r.label) & set(r.pal), name)
        self.assertGreater(swept, 3)


class WR12Wording(unittest.TestCase):
    def test_no_facility_safety_overclaim(self):
        root = Path(__file__).resolve().parent.parent
        files = list((root / "RobustFormulation").rglob("*.lean")) + list(
            (root / "python").glob("*.py"))
        files.append(root / "RobustFormulation.lean")
        needle = "safe under " + "21 CFR"
        hits = [str(f) for f in files if needle in f.read_text(encoding="utf8")]
        self.assertEqual(hits, [])
        self.assertIn("passes the modeled schedule checks under the\n    stated wash assumptions",
                      av.LEAN_TEMPLATE_P9)
        witness = (root / "RobustFormulation" / "Phase9Witnesses.lean").read_text(encoding="utf8")
        self.assertIn("passes the modeled schedule checks under the", witness)


class WR01CombinedCausal(unittest.TestCase):
    """WR-01: same-line order and cross-line rework must admit one happens-before order."""

    def back(self):
        return [av.make_run(0, A, 0, S[0], parents=(1,), rank=2),
                av.make_run(1, "Line_B", 0, S[0], parents=(2,), rank=1),
                av.make_run(2, A, 1, S[0], rank=0)]

    def interleaved(self):
        return [av.make_run(0, A, 0, S[0]),
                av.make_run(1, "Line_B", 0, S[0], parents=(0,), rank=1),
                av.make_run(2, "Line_B", 1, S[0]),
                av.make_run(3, A, 1, S[0], parents=(2,), rank=1)]

    def test_back_invalid_all_tiers(self):
        back = self.back()
        self.assertTrue(av.check_same_line_rework_causal(back))
        self.assertFalse(av.check_combined_acyclic(back))
        self.assertEqual(av.evaluate_schedule(back), X)
        self.assertEqual(av.evaluate_designated_plant_schedule(back), X)
        self.assertEqual(av.evaluate_frozen_allergen_schedule(back), X)
        self.assertEqual(av.evaluate_frozen_allergen_schedule(iter(back)), X)

    def test_interleaved_verified_all_tiers(self):
        runs = self.interleaved()
        self.assertTrue(av.check_combined_acyclic(runs))
        self.assertEqual(av.combined_ranks(runs), ((0, 0), (1, 1), (2, 2), (3, 3)))
        self.assertEqual(av.evaluate_schedule(runs), V)
        self.assertEqual(av.evaluate_designated_plant_schedule(runs), V)
        self.assertEqual(av.evaluate_frozen_allergen_schedule(runs), V)

    def test_benchmarks_and_empty_acyclic(self):
        self.assertTrue(av.check_combined_acyclic([]))
        swept = 0
        for key, runs in av.benchmarks(S).items():
            if all(isinstance(r, av.Run) for r in runs) and av.check_rework_graph_valid(runs):
                self.assertTrue(av.check_combined_acyclic(runs), key)
                swept += 1
        self.assertGreater(swept, 10)

    def test_rank_semantics_match_lean(self):
        """Ids on a cycle are never assigned and default to rank 0, as `rankOf` does."""
        ranks = av.combined_ranks(self.back())
        self.assertEqual(ranks, ())
        self.assertEqual(av.rank_of(ranks, 5), 0)


if __name__ == "__main__":
    unittest.main()
