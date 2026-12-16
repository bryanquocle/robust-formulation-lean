"""Unit checks for CSV ingestion (RT-08, RT-01 mirror) and the exact Phase 3 pipeline.

Run: python -m unittest python/test_solve_and_emit.py
Solver tests are skipped when scipy/numpy are unavailable."""

from __future__ import annotations

import csv
import decimal
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import solve_and_emit as se  # noqa: E402
from solve_and_emit import validate_csv  # noqa: E402
from fractions import Fraction  # noqa: E402
from dataclasses import replace  # noqa: E402

try:
    import numpy  # noqa: F401
    import scipy.optimize  # noqa: F401
    HAVE_SCIPY = True
except ImportError:
    HAVE_SCIPY = False

REPO = Path(__file__).resolve().parent.parent
GOOD_CSV = REPO / "data" / "sausage_ingredients.csv"


_TMP = tempfile.TemporaryDirectory()


def tearDownModule():
    _TMP.cleanup()


def write_variant(edit) -> Path:
    with GOOD_CSV.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        fields = reader.fieldnames
        rows = list(reader)
    rows = edit(rows)
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"variant_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    return tmp


write_variant.count = 0


def set_field(row: int, field: str, value: str):
    def edit(rows):
        rows[row][field] = value
        return rows
    return edit


class CsvIngestion(unittest.TestCase):
    def test_valid_csv_passes(self):
        self.assertEqual(len(validate_csv(GOOD_CSV)), 6)

    def test_float_rounding_nominal_above_max_rejected(self):
        # beef fat: 0.20000000000000001 / 0.20 / 0.20 (nom > max only under exact parsing)
        def edit(rows):
            rows[0]["fat_min"], rows[0]["fat_nom"], rows[0]["fat_max"] = "0.20", "0.20000000000000001", "0.20"
            return rows
        with self.assertRaisesRegex(ValueError, "invalid bounds"):
            validate_csv(write_variant(edit))

    def test_nan_cost_rejected(self):
        with self.assertRaisesRegex(ValueError, "non-finite"):
            validate_csv(write_variant(set_field(0, "cost_per_kg", "NaN")))

    def test_infinite_fraction_rejected(self):
        with self.assertRaisesRegex(ValueError, "non-finite"):
            validate_csv(write_variant(set_field(0, "fat_max", "Infinity")))

    def test_junk_number_rejected(self):
        with self.assertRaisesRegex(ValueError, "not a number"):
            validate_csv(write_variant(set_field(0, "protein_nom", "0.1.7")))

    def test_negative_cost_rejected(self):
        with self.assertRaisesRegex(ValueError, "negative cost"):
            validate_csv(write_variant(set_field(2, "cost_per_kg", "-0.01")))

    def test_fraction_above_one_rejected(self):
        with self.assertRaisesRegex(ValueError, "invalid bounds"):
            validate_csv(write_variant(set_field(2, "moisture_max", "1.0000001")))

    def test_duplicate_name_rejected(self):
        def edit(rows):
            rows[1]["ingredient"] = rows[0]["ingredient"]
            return rows
        with self.assertRaisesRegex(ValueError, "duplicate ingredient name"):
            validate_csv(write_variant(edit))

    def test_poultry_role_accepted(self):
        def edit(rows):
            rows[1]["role"] = "poultry_meat"
            return rows
        self.assertEqual(len(validate_csv(write_variant(edit))), 6)

    def test_role_group_mismatch_rejected(self):
        # RT-01 mirror: SPI labeled group1
        with self.assertRaisesRegex(ValueError, "inconsistent with protein_group"):
            validate_csv(write_variant(set_field(3, "protein_group", "group1")))

    def test_water_with_protein_rejected(self):
        with self.assertRaisesRegex(ValueError, "inconsistent with protein_group"):
            validate_csv(write_variant(set_field(2, "protein_max", "0.01")))

    def test_seasoning_none_requires_zero_protein(self):
        with self.assertRaisesRegex(ValueError, "inconsistent with protein_group"):
            validate_csv(write_variant(set_field(5, "protein_group", "none")))

    def test_role_group_table(self):
        rg = se.role_group_valid
        self.assertTrue(rg("skeletal_meat", "group1", False))
        self.assertFalse(rg("skeletal_meat", "group2", False))
        self.assertTrue(rg("poultry_meat", "group1", False))
        self.assertTrue(rg("binder_spi", "group2", False))
        self.assertFalse(rg("salt", "none", False))
        self.assertTrue(rg("salt", "none", True))
        self.assertTrue(rg("seasoning", "none", True))
        self.assertFalse(rg("water_ice", "group2", True))


class ExactLinearAlgebra(unittest.TestCase):
    def test_solve_square_exact(self):
        x = se.solve_square([[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)]], [Fraction(1), Fraction(2)])
        self.assertEqual(x, [Fraction(1, 5), Fraction(3, 5)])

    def test_robust_rows_shape_and_mirror(self):
        ings = se.load_ingredients(GOOD_CSV)
        lp = se.build_robust_lp(se.DEFAULT_LIMITS, ings)
        self.assertEqual(len(lp.A), se.ROBUST_M)
        self.assertTrue(all(len(r) == len(ings) for r in lp.A))
        # fat row at Y_lo: -fat_hi per ingredient, rhs -(0.30 * 0.88)
        self.assertEqual(lp.A[8][0], Fraction(-22, 100))
        self.assertEqual(lp.b[8], -Fraction(3, 10) * Fraction(22, 25))
        # branch 2 ignores group-2 protein: SPI coefficient = -(fat_hi + moist_hi)
        self.assertEqual(lp.A[12][3], -(Fraction(15, 1000) + Fraction(6, 100)))

    def test_check_primal_dual_rejects_bad_lengths(self):
        lp = se.LP([[Fraction(1), Fraction(1)]], [Fraction(1)], [Fraction(1), Fraction(2)])
        good = se.Certificate([Fraction(1), Fraction(0)], [Fraction(1)], Fraction(1))
        self.assertTrue(se.check_primal_dual(lp, good))
        self.assertFalse(se.check_primal_dual(lp, se.Certificate([Fraction(1), Fraction(0), Fraction(0)], [Fraction(1)], Fraction(1))))
        self.assertFalse(se.check_primal_dual(lp, se.Certificate([Fraction(0), Fraction(1)], [Fraction(1)], Fraction(2))))



def write_raw(rows: list[list[str]]) -> Path:
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"raw_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        csv.writer(handle).writerows(rows)
    return tmp


def good_raw() -> list[list[str]]:
    with GOOD_CSV.open(encoding="utf-8", newline="") as handle:
        return list(csv.reader(handle))


class HeaderGuard(unittest.TestCase):
    """P3-03: DictReader keeps the last of two equal column names; the header is checked first."""

    def test_duplicate_header_prepended(self):
        rows = good_raw()
        idx = rows[0].index("fat_max")
        shadow = [["0.32" if j else row[idx], *row] for j, row in enumerate(rows)]
        with self.assertRaisesRegex(ValueError, "duplicate column"):
            validate_csv(write_raw(shadow))

    def test_duplicate_header_appended(self):
        rows = good_raw()
        idx = rows[0].index("fat_max")
        shadow = [[*row, "0.32" if j else row[idx]] for j, row in enumerate(rows)]
        with self.assertRaisesRegex(ValueError, "duplicate column"):
            validate_csv(write_raw(shadow))

    def test_blank_header_rejected(self):
        rows = [[*row, ""] for row in good_raw()]
        with self.assertRaisesRegex(ValueError, "blank column"):
            validate_csv(write_raw(rows))

    def test_missing_header_rejected(self):
        rows = good_raw()
        idx = rows[0].index("salt_max")
        rows = [[v for k, v in enumerate(row) if k != idx] for row in rows]
        with self.assertRaisesRegex(ValueError, "missing required"):
            validate_csv(write_raw(rows))

    def test_valid_header_passes(self):
        self.assertEqual(len(validate_csv(write_raw(good_raw()))), 6)


class ExactCertificates(unittest.TestCase):
    def test_duplicate_row_duals_canonicalized(self):
        A = [[Fraction(1)], [Fraction(2)], [Fraction(1)]]
        lp = se.LP(A, [Fraction(1), Fraction(0), Fraction(1)], [Fraction(1)])
        y = se.canonical_duals(lp, [Fraction(0), Fraction(0), Fraction(1)])
        self.assertEqual(y, [Fraction(1), Fraction(0), Fraction(0)])

    def test_primitive_ray(self):
        self.assertEqual(se.primitive([Fraction(1, 2), Fraction(0), Fraction(3, 4)]),
                         [Fraction(2), Fraction(0), Fraction(3)])

    def test_farkas_tight_contradiction(self):
        # P3-08: x >= 1 and x <= 0.9999999999 -> exact ray [1, 1]
        tiny = se.LP([[Fraction(1)], [Fraction(-1)]], [Fraction(1), -Fraction("0.9999999999")], [Fraction(1)])
        ray = se.farkas_ray(tiny)
        self.assertEqual(ray, [Fraction(1), Fraction(1)])
        self.assertTrue(se.check_farkas_ineq(tiny, ray))

    def test_farkas_near_boundary_feasible_control(self):
        ok = se.LP([[Fraction(1)], [Fraction(-1)]], [Fraction(1), -Fraction("1.0000000001")], [Fraction(1)])
        with self.assertRaisesRegex(ValueError, "failed to extract Farkas ray"):
            se.farkas_ray(ok)

    def test_invalid_certificates_rejected(self):
        lp = se.LP([[Fraction(v) for v in r] for r in [[1, 1, -1], [1, -1, 1]]],
                   [Fraction(1)] * 2, [Fraction(v) for v in [1, 0, 0]])
        good = se.Certificate([Fraction(1), Fraction(0), Fraction(0)], [Fraction(1, 2)] * 2, Fraction(1))
        self.assertTrue(se.check_primal_dual(lp, good))
        self.assertFalse(se.check_primal_dual(lp, se.Certificate(good.x, [Fraction(1), Fraction(0)], Fraction(1))))

    def test_case_c_widen_declared(self):
        ings = se.load_ingredients(GOOD_CSV)
        wide = se.widen(ings)
        self.assertEqual(wide[0].protein, (Fraction(8, 100), ings[0].protein[1]))
        self.assertEqual(wide[1].protein, (Fraction(5, 100), ings[1].protein[1]))
        self.assertEqual(wide[2:], ings[2:])

    def test_case_d_recipe(self):
        self.assertEqual(se.CASE_D_RECIPE, (0, 0, Fraction(96, 125), Fraction(1, 5), Fraction(17, 1000), Fraction(3, 200)))
        self.assertEqual(sum(se.CASE_D_RECIPE), 1)


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class SolverFixes(unittest.TestCase):
    def test_degenerate_vertex_recovered(self):
        # P3-07: optimum x = (1, 0, 0) needs a zero-valued column in the basis
        lp = se.LP([[Fraction(v) for v in r] for r in [[1, 1, -1], [1, -1, 1]]],
                   [Fraction(1)] * 2, [Fraction(v) for v in [1, 0, 0]])
        cert = se.exact_vertex(lp, se.highs(lp))
        self.assertTrue(se.check_primal_dual(lp, cert))
        self.assertEqual(cert.obj, 1)
        self.assertEqual(list(cert.y), [Fraction(1, 2), Fraction(1, 2)])


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Pipeline(unittest.TestCase):
    def test_pipeline_exact_certificates(self):
        out_path = Path(_TMP.name) / "Witnesses.lean"
        out = se.run_pipeline(GOOD_CSV, out_path)
        self.assertEqual(out["por"], out["robust_obj"] - out["nominal_obj"])
        self.assertGreater(out["por"], 0)
        self.assertIn(out["violated_conjunct"], (6, 7))
        self.assertEqual(sum(out["robust_x"]), 1)
        text = out_path.read_text(encoding="utf-8")
        for name in ("caseA_price_of_robustness", "caseB_not_compliant", "caseC_ray_checks",
                     "caseD_rejected", "tamper_rejected_by_canonical_lp"):
            self.assertIn(name, text)
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)

    def test_case_b_lot_mass_closed_and_isolated(self):
        out = se.run_pipeline(GOOD_CSV, Path(_TMP.name) / "Witnesses_b.lean")
        self.assertTrue(all(se.mass_closed(c) for c in out["adv_lot"]))
        self.assertIn(out["yield_only_conjunct"], (6, 7))
        self.assertIn(out["coa_only_conjunct"], (6, 7))
        self.assertEqual(out["adv_y"], se.DEFAULT_LIMITS.y_lo)

    def test_benchmark_numbers_unchanged(self):
        out = se.run_pipeline(GOOD_CSV, Path(_TMP.name) / "Witnesses_n.lean")
        self.assertEqual(out["robust_obj"], Fraction(75400032293, 20200000000))
        self.assertEqual(out["nominal_obj"], Fraction(25014841, 8125000))
        self.assertEqual(out["por"], Fraction(171720758689, 262600000000))

    def test_emitted_file_matches_committed(self):
        out_path = Path(_TMP.name) / "Witnesses_check.lean"
        se.run_pipeline(GOOD_CSV, out_path)
        committed = REPO / "RobustFormulation" / "Witnesses.lean"
        self.assertEqual(out_path.read_text(encoding="utf-8"), committed.read_text(encoding="utf-8"))


def overfull_beef(rows):
    """Beef lower corner 0.18 fat + 0.66 moisture + 0.17 protein = 1.01 (still a valid v1 CSV)."""
    rows[0].update(moisture_min="0.66", moisture_nom="0.66", moisture_max="0.70",
                   protein_min="0.17", protein_nom="0.17")
    return rows


class CoupledMirror(unittest.TestCase):
    """Phase 4 mirrors of Lean `coupledUpper` / `checkCoupledLineValid` (no scipy needed)."""

    def setUp(self):
        self.ings = {i.name: i for i in se.load_ingredients(GOOD_CSV)}

    def test_coupled_upper_values(self):
        beef, pork = self.ings["beef_80_20"], self.ings["pork_50_50"]
        self.assertEqual(se.upper("branch2", beef), Fraction(11, 50))
        self.assertEqual(se.coupled_upper("branch2", beef), Fraction(1, 5))
        self.assertEqual(se.coupled_upper("branch2", pork), Fraction(11, 20))
        self.assertEqual(se.coupled_upper("fat", beef), Fraction(11, 50))

    def test_coupled_upper_never_above_box(self):
        for ing in self.ings.values():
            for name in ("fat", "branch1", "branch2", "salt"):
                self.assertLessEqual(se.coupled_upper(name, ing), se.upper(name, ing))

    def test_coupled_rows_differ_only_on_upper_rows(self):
        ings = list(self.ings.values())
        v1 = se.build_robust_lp(se.DEFAULT_LIMITS, ings)
        cp = se.build_coupled_robust_lp(se.DEFAULT_LIMITS, ings)
        changed = {i for i in range(se.ROBUST_M) if v1.A[i] != cp.A[i]}
        self.assertTrue(changed <= {8, 9, 10, 11, 12, 13, 18, 19})
        self.assertEqual(changed, {10, 11, 12, 13})
        self.assertEqual(v1.b, cp.b)

    def test_shipped_csv_passes_guard(self):
        se.check_coupled_inputs(list(self.ings.values()))

    def test_sum_lo_above_one_rejected(self):
        path = write_variant(overfull_beef)
        validate_csv(path)  # still a valid v1 CSV
        with self.assertRaisesRegex(ValueError, "coupled box empty"):
            se.check_coupled_inputs(se.load_ingredients(path))
        with self.assertRaisesRegex(ValueError, "coupled box empty"):
            se.run_pipeline_phase4(path, Path(_TMP.name) / "P4_bad.lean")


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase4Pipeline(unittest.TestCase):
    def test_coupled_numbers_exact(self):
        out = se.run_pipeline_phase4(GOOD_CSV, Path(_TMP.name) / "P4_n.lean")
        self.assertEqual(out["coupled_obj"], Fraction(2319860921, 650000000))
        self.assertEqual(out["por"], Fraction(24513357, 50000000))
        self.assertEqual(out["saving"], Fraction(1719064309, 10504000000))
        self.assertEqual(out["robust_obj"] - out["coupled_obj"], out["saving"])
        self.assertEqual(sum(out["coupled_x"]), 1)

    def test_separation_and_corner(self):
        out = se.run_pipeline_phase4(GOOD_CSV, Path(_TMP.name) / "P4_s.lean")
        self.assertEqual(out["v1_failed_rows"], [13])
        self.assertTrue(out["corner_over"])
        self.assertFalse(all(se.mass_closed(c) for c in out["corner_lot"]))
        self.assertGreater(sum(out["ray"]), 0)

    def test_phase4_emitted_file_matches_committed(self):
        out_path = Path(_TMP.name) / "Phase4Witnesses_check.lean"
        se.run_pipeline_phase4(GOOD_CSV, out_path)
        committed = REPO / "RobustFormulation" / "Phase4Witnesses.lean"
        text = out_path.read_text(encoding="utf-8")
        self.assertEqual(text, committed.read_text(encoding="utf-8"))
        self.assertNotIn("sorry", text)
        self.assertNotIn("native_decide", text)

    def test_v1_output_unchanged_by_phase4(self):
        out_path = Path(_TMP.name) / "Witnesses_after_p4.lean"
        se.run_pipeline_phase4(GOOD_CSV, Path(_TMP.name) / "P4_x.lean")
        se.run_pipeline(GOOD_CSV, out_path)
        committed = REPO / "RobustFormulation" / "Witnesses.lean"
        self.assertEqual(out_path.read_text(encoding="utf-8"), committed.read_text(encoding="utf-8"))


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase4Gate3(unittest.TestCase):
    """Gate 3 remediation (audits/phase-4/Phase4-Remediation-Handoff.md)."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P4_gate3.lean"
        cls.out = se.run_pipeline_phase4(GOOD_CSV, cls.path)
        cls.text = cls.path.read_text(encoding="utf-8")
        cls.ings = se.load_ingredients(GOOD_CSV)

    def test_designated_por_emitted(self):
        self.assertIn("def checkDesignatedCoupledPoR (rob nom : PrimalDualCert) : Bool :", self.text)
        self.assertIn("theorem coupledA_designated_por_certified", self.text)
        self.assertIn("checkCoupledPriceOfRobustness L ings noms yNom rob nom", self.text)
        self.assertIn("yNom = (9/10)", self.text)
        self.assertIn("evaluateFrozenCoupledBenchmark", self.text)  # rounding note in header

    def test_benchmarks_preserved(self):
        self.assertEqual(self.out["nominal_obj"], Fraction(25014841, 8125000))
        self.assertEqual(self.out["robust_obj"], Fraction(75400032293, 20200000000))
        self.assertEqual(self.out["coupled_obj"], Fraction(2319860921, 650000000))
        self.assertEqual(self.out["por"], Fraction(24513357, 50000000))
        self.assertEqual(self.out["saving"], Fraction(1719064309, 10504000000))

    def test_exact_optimum_feasible(self):
        self.assertTrue(se.coupled_feasible(se.DEFAULT_LIMITS, self.ings, self.out["coupled_x"]))

    def test_rounded_variant_rejected(self):
        x = self.out["coupled_x"]
        for places in (3, 4):
            disp = se.round_display(x, places)
            self.assertNotEqual(disp, list(x))
            self.assertFalse(se.coupled_feasible(se.DEFAULT_LIMITS, self.ings, disp))
        shown = [Fraction(402, 1000), Fraction(330, 1000), Fraction(220, 1000),
                 Fraction(176, 10000), Fraction(155, 10000), Fraction(150, 10000)]
        self.assertEqual(sum(shown), Fraction(10001, 10000))  # displayed table sums to 100.01%
        self.assertFalse(se.coupled_feasible(se.DEFAULT_LIMITS, self.ings, shown))
        water_cut = [Fraction(402, 1000), Fraction(33, 100), Fraction(2199, 10000),
                     Fraction(176, 10000), Fraction(155, 10000), Fraction(15, 1000)]
        self.assertEqual(sum(water_cut), 1)
        self.assertFalse(se.coupled_feasible(se.DEFAULT_LIMITS, self.ings, water_cut))

    def test_wrong_length_rejected(self):
        x = list(self.out["coupled_x"])
        self.assertFalse(se.coupled_feasible(se.DEFAULT_LIMITS, self.ings, x + [Fraction(-1)]))
        self.assertFalse(se.coupled_feasible(se.DEFAULT_LIMITS, self.ings, x[:-1]))

    def test_rounding_warning_text(self):
        self.assertIn("display-only", se.ROUNDING_WARNING)
        self.assertIn("evaluateFrozenCoupledBenchmark", se.ROUNDING_WARNING)

    def test_regeneration_byte_identical_both(self):
        for name, fn in (("Witnesses.lean", se.run_pipeline), ("Phase4Witnesses.lean", se.run_pipeline_phase4)):
            a, b = Path(_TMP.name) / f"g1_{name}", Path(_TMP.name) / f"g2_{name}"
            fn(GOOD_CSV, a)
            fn(GOOD_CSV, b)
            committed = (REPO / "RobustFormulation" / name).read_text(encoding="utf-8")
            self.assertEqual(a.read_bytes(), b.read_bytes())
            self.assertEqual(a.read_text(encoding="utf-8"), committed)


P5_CSV = REPO / "data" / "sausage_ingredients_p5.csv"


def write_p5_variant(edit) -> Path:
    with P5_CSV.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        fields = reader.fieldnames
        rows = list(reader)
    rows = edit(rows)
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"p5_variant_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    return tmp


class Phase5Ingestion(unittest.TestCase):
    """Residual CSV validation and exact slab mirrors (no solver needed)."""

    def test_p5_csv_loads(self):
        ings = se.load_slab_ingredients(P5_CSV)
        self.assertEqual(len(ings), 6)
        self.assertEqual([s.ing for s in ings], se.load_ingredients(GOOD_CSV))
        self.assertEqual(ings[3].residual, (Fraction(2, 100), Fraction(4, 100)))
        self.assertTrue(all(se.slab_line_valid(s) for s in ings))

    def test_residual_bounds_rejected(self):
        for field, value in (("residual_min", "-0.01"), ("residual_max", "1.5"),
                             ("residual_min", "0.02"), ("residual_nom", "abc")):
            bad = write_p5_variant(set_field(0, field, value))
            with self.assertRaises(ValueError, msg=f"{field}={value}"):
                se.validate_p5_csv(bad)

    def test_nominal_closure_rejected(self):
        bad = write_p5_variant(set_field(3, "residual_min", "0.035"))  # SPI nominal sum 0.97 > 1 - 0.035
        with self.assertRaises(ValueError):
            se.validate_p5_csv(bad)

    def test_empty_slab_rejected(self):
        def edit(rows):
            rows[0]["moisture_min"], rows[0]["moisture_nom"], rows[0]["moisture_max"] = "0.50", "0.55", "0.55"
            rows[0]["fat_nom"], rows[0]["protein_nom"] = "0.22", "0.18"
            rows[0]["residual_min"], rows[0]["residual_nom"], rows[0]["residual_max"] = "0", "0.05", "0.05"
            return rows
        slab = se.load_slab_ingredients(write_p5_variant(edit))[0]
        self.assertTrue(se.coupled_line_valid(slab.ing))
        self.assertFalse(se.slab_line_valid(replace_residual(slab, (Fraction(0), Fraction(1, 100)))))

    def test_salty_slab_upper_exact(self):
        lo = [Fraction(0), Fraction(1, 10), Fraction(0), Fraction(0)]
        hi = [Fraction(0), Fraction(1, 10), Fraction(0), Fraction(1)]
        k = [Fraction(0), Fraction(0), Fraction(0), Fraction(2)]
        self.assertEqual(se.slab_upper_vec(k, lo, hi, Fraction(0), Fraction(1)), Fraction(9, 5))

    def test_tighten_limits(self):
        lim, tl = se.DEFAULT_LIMITS, se.tighten_limits(se.DEFAULT_LIMITS, se.DEFAULT_MARGINS)
        self.assertEqual(tl.max_fat, lim.max_fat - Fraction(1, 400))
        self.assertEqual(tl.min_protein, lim.min_protein + Fraction(1, 400))
        self.assertEqual((tl.y_lo, tl.y_hi), (lim.y_lo - Fraction(1, 200), lim.y_hi + Fraction(1, 200)))

    def test_plant_batches(self):
        ings = se.load_slab_ingredients(P5_CSV)
        lim = se.DEFAULT_LIMITS
        tl = se.tighten_limits(lim, se.DEFAULT_MARGINS)
        self.assertTrue(se.check_plant_batch(lim, ings, se.BATCH_5B1))
        self.assertTrue(se.check_plant_batch(tl, ings, se.BATCH_5B2))
        self.assertFalse(se.check_plant_batch(tl, ings, se.BATCH_5B1))
        self.assertFalse(se.check_plant_batch(lim, ings, list(se.BATCH_5B1) + [Fraction(0)]))
        self.assertFalse(se.check_plant_batch(lim, ings, se.BATCH_5B1[:-1]))
        self.assertEqual(sum(se.BATCH_5B1), 100)
        self.assertEqual(sum(se.BATCH_5B2), 100)


def replace_residual(slab, residual):
    return se.SlabIngredient(slab.ing, residual)


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase5Pipeline(unittest.TestCase):
    """SPEC.md §8 exact targets, byte identity and determinism."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P5_a.lean"
        cls.out = se.run_pipeline_phase5(P5_CSV, cls.path, v1_csv=GOOD_CSV)
        cls.text = cls.path.read_text(encoding="utf-8")

    def test_seven_exact_targets(self):
        o = self.out
        self.assertEqual(o["slab_obj"], Fraction(230823137157, 64675000000))
        self.assertEqual(o["slab_obj"] - o["nominal_obj"], Fraction(2438846369, 4975000000))
        self.assertEqual(o["rescue_obj"], Fraction(15195533967, 3184000000))
        self.assertEqual(o["s1_obj"], Fraction(144772158772843, 40421875000000))
        self.assertEqual(o["b1_cost"], Fraction(359947, 100000))
        self.assertEqual(o["s2_obj"], Fraction(192181516224677, 51740000000000))
        self.assertEqual(o["b2_cost"], Fraction(372977, 100000))

    def test_v1_and_phase4_benchmarks_preserved(self):
        self.assertEqual(self.out["nominal_obj"], Fraction(25014841, 8125000))
        self.assertEqual(self.out["coupled_obj"], Fraction(2319860921, 650000000))

    def test_separation_and_c5(self):
        self.assertEqual(self.out["p4_failed_rows"], [13])
        self.assertEqual(sum(self.out["slab_x"]), 1)
        self.assertGreater(sum(self.out["c5_ray"]), 0)
        self.assertEqual(self.out["slab_scale_fails"], [6, 8, 15, 17])
        self.assertEqual(self.out["slab_tight_fails"], [6, 8, 15, 17])

    def test_ordering(self):
        o = self.out
        self.assertLess(o["slab_obj"], o["coupled_obj"])
        self.assertLess(o["slab_obj"], o["s1_obj"])
        self.assertLess(o["s1_obj"], o["b1_cost"])
        self.assertLess(o["s2_obj"], o["b2_cost"])
        self.assertLess(o["b2_cost"], Fraction(75400032293, 20200000000))

    def test_designated_por_emitted(self):
        self.assertIn("def checkDesignatedSlabPoR (rob nom : PrimalDualCert) : Bool :=", self.text)
        self.assertIn("checkSlabPriceOfRobustness L ings5 noms5 yNom5 rob nom", self.text)
        self.assertIn("theorem slabA_designated_por_certified", self.text)
        for bad in ("sorry", "native_decide", "ofReduceBool"):
            self.assertNotIn(bad, self.text)

    def test_regeneration_byte_identical_all_three(self):
        jobs = (("Witnesses.lean", lambda o: se.run_pipeline(GOOD_CSV, o)),
                ("Phase4Witnesses.lean", lambda o: se.run_pipeline_phase4(GOOD_CSV, o)),
                ("Phase5Witnesses.lean", lambda o: se.run_pipeline_phase5(P5_CSV, o, v1_csv=GOOD_CSV)))
        for name, fn in jobs:
            a, b = Path(_TMP.name) / f"p5g1_{name}", Path(_TMP.name) / f"p5g2_{name}"
            fn(a)
            fn(b)
            committed = (REPO / "RobustFormulation" / name).read_bytes()
            self.assertEqual(a.read_bytes(), b.read_bytes(), name)
            self.assertEqual(a.read_bytes(), committed, name)


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase5Gate3(unittest.TestCase):
    """audits/phase-5/Phase5-Claude-Remediation.md Tracks A and B (Python side)."""

    @classmethod
    def setUpClass(cls):
        cls.I = se.load_slab_ingredients(P5_CSV)
        cls.L = se.DEFAULT_LIMITS
        cls.T = se.DEFAULT_TAUS
        cls.risky = [Fraction("40.8"), Fraction("32.7"), *se.BATCH_5B1[2:]]
        cls.slurry = [0, 0, Fraction("76.8"), 20, Fraction("1.7"), Fraction("1.5")]
        cls.dup = se.SlabIngredient(cls.I[0].ing, (Fraction(9, 1000), Fraction(12, 1000)))

    def test_p501_risky(self):
        self.assertEqual(se.plant_batch_failures(self.L, self.I, self.risky), [8, 15])
        self.assertFalse(se.check_plant_batch(self.L, self.I, self.risky))

    def test_p501_check_plant_batch_rejects(self):
        L, I, T = self.L, self.I, self.T
        bad_lim = replace(L, y_lo=Fraction(0))
        cases = {
            "batch=1": lambda: se.check_plant_batch(L, I, self.risky, batch=1),
            "negated taus": lambda: se.check_plant_batch(L, I, self.risky, [-t for t in T]),
            "slurry [-1]*6": lambda: se.check_plant_batch(L, I, self.slurry, [-1] * 6),
            "duplicate clash": lambda: se.check_plant_batch(L, I + [self.dup], list(se.BATCH_5B1) + [0], list(T) + [0]),
            "negative band": lambda: se.check_plant_batch(L, I, se.BATCH_5B1, band=Fraction(-1)),
            "invalid lim": lambda: se.check_plant_batch(bad_lim, I, se.BATCH_5B1),
            "short taus": lambda: se.check_plant_batch(L, I, se.BATCH_5B1, []),
            "long taus": lambda: se.check_plant_batch(L, I, se.BATCH_5B1, list(T) + [999]),
        }
        for name, fn in cases.items():
            self.assertFalse(fn(), name)
        self.assertTrue(se.check_plant_batch(L, I, se.BATCH_5B1))

    def test_p501_raises(self):
        L, I, T, B = self.L, self.I, self.T, se.DEFAULT_BAND
        bad_lim = replace(L, min_salt=Fraction(1, 10))  # min_salt > max_salt
        for taus, band, lim, ings in (([], B, L, I), (list(T) + [999], B, L, I),
                                      ([-t for t in T], B, L, I), (T, Fraction(-1), L, I),
                                      (T, B, bad_lim, I), (list(T) + [0], B, L, I + [self.dup])):
            with self.assertRaises(ValueError):
                se.build_scale_slab_lp(lim, ings, taus, band)
            masses = list(se.BATCH_5B1) + [0] * (len(ings) - len(I))
            with self.assertRaises(ValueError):
                se.plant_batch_failures(lim, ings, masses, taus, band)

    def test_p501_consistent_split_allowed(self):
        twin = se.SlabIngredient(self.I[0].ing, self.I[0].residual)
        self.assertTrue(se.slab_duplicates_consistent(self.I + [twin]))
        self.assertTrue(se.check_plant_batch(self.L, self.I + [twin], list(se.BATCH_5B1) + [0], list(self.T) + [0]))

    def test_p504_exact_nominal_closure(self):
        se.validate_p5_csv(P5_CSV)
        bad = write_p5_variant(set_field(0, "residual_nom", "0.012"))
        with self.assertRaises(ValueError):
            se.validate_p5_csv(bad)

    def test_p505_reoptimized_rescue(self):
        wide = [se.SlabIngredient(w, s.residual) for w, s in zip(se.widen(se.load_ingredients(GOOD_CSV)), self.I)]
        out = se.run_pipeline_phase5(P5_CSV, Path(_TMP.name) / "P5_g3.lean", v1_csv=GOOD_CSV)
        extra = [replace(wide[0], residual=(wide[0].residual[0], Fraction(13, 1000)))] + wide[1:]
        lp = se.build_slab_robust_lp(self.L, extra)
        fixed = se.mat_vec(lp.A, out["rescue_x"])
        self.assertTrue(any(fixed[i] < lp.b[i] for i in range(len(lp.b))))
        self.assertEqual(se.solve_exact(lp).obj, Fraction(60759638407, 12636500000))

    def test_p507_checked_tighten_limits(self):
        L = self.L
        self.assertEqual(se.checked_tighten_limits(L, se.DEFAULT_MARGINS),
                         se.tighten_limits(L, se.DEFAULT_MARGINS))
        relax = se.Margins(Fraction(-1, 1000), 0, Fraction(-1, 1000), 0, 0, 0, 0)
        inverted = replace(se.DEFAULT_MARGINS, salt_lo=Fraction(1, 100))
        below = replace(se.DEFAULT_MARGINS, fat=Fraction(31, 100))
        for m in (relax, inverted, below):
            self.assertFalse(se.margins_valid(L, m))
            with self.assertRaises(ValueError):
                se.checked_tighten_limits(L, m)


DAIRY_CSV = REPO / "data" / "dairy_streams.csv"


def write_dairy_variant(edit) -> Path:
    with DAIRY_CSV.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        fields = reader.fieldnames
        rows = list(reader)
    rows = edit(rows)
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"dairy_variant_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    return tmp


class Phase6Ingestion(unittest.TestCase):
    """Dairy CSV contract and Lean-parity preflight (no solver needed)."""

    @classmethod
    def setUpClass(cls):
        cls.S = se.load_dairy_streams(DAIRY_CSV)
        cls.L = se.DEFAULT_DAIRY_LIMITS
        cls.T = list(se.DEFAULT_DAIRY_TAUS)

    def test_csv_loads(self):
        self.assertEqual([s.name for s in self.S],
                         ["raw_milk", "raw_skim", "cream_40", "condensed_skim", "nfdm"])
        self.assertTrue(all(sum(s.nominal) == 1 for s in self.S))
        self.assertTrue(all(se.dairy_line_valid(s) for s in self.S))

    def test_csv_rejections(self):
        cases = [set_field(0, "fat_nom", "0.0380"),          # closure broken
                 set_field(0, "fat_min", "0.0400"),          # min > nom
                 set_field(0, "water_max", "1.2"),           # > 1
                 set_field(0, "cost_per_kg", "-1"),
                 set_field(0, "role", "whey"),
                 set_field(1, "stream", "raw_milk"),         # duplicate name
                 set_field(0, "msnf_nom", "abc")]

        def shrink(rows):  # sum(max) < 1 with nominal closure kept
            rows[0]["water_min"], rows[0]["water_nom"], rows[0]["water_max"] = "0.8600", "0.8700", "0.8700"
            rows[0]["fat_nom"], rows[0]["msnf_nom"] = "0.0395", "0.0890"
            return rows
        cases.append(shrink)
        for edit in cases:
            with self.assertRaises(ValueError):
                se.validate_dairy_csv(write_dairy_variant(edit))

    def test_limits_and_duplicates(self):
        self.assertTrue(se.dairy_limits_valid(self.L))
        self.assertFalse(se.dairy_limits_valid(replace(self.L, min_fat=Fraction(1, 20))))
        self.assertFalse(se.dairy_limits_valid(replace(self.L, max_ts=Fraction(-1))))
        clash = replace(self.S[0], cost=Fraction(1, 10))
        self.assertFalse(se.dairy_duplicates_consistent(self.S + [clash]))
        self.assertTrue(se.dairy_duplicates_consistent(self.S + [self.S[0]]))

    def test_silo_sheet_and_rejections(self):
        L, S, T, B = self.L, self.S, self.T, list(se.SILO_SHEET)
        self.assertTrue(se.check_designated_dairy_batch(L, S, B))
        self.assertEqual(sum(B), 10000)
        off = [Fraction("9387.5"), Fraction("581.5"), 5, 26, 0]
        rejects = {
            "negative taus": lambda: se.check_dairy_batch(L, S, B, [-t for t in T]),
            "negative batch": lambda: se.check_dairy_batch(L, S, B, batch=-10000),
            "negative masses": lambda: se.check_dairy_batch(L, S, [-m for m in B]),
            "short taus": lambda: se.check_dairy_batch(L, S, B, []),
            "long taus": lambda: se.check_dairy_batch(L, S, B, list(T) + [0]),
            "short masses": lambda: se.check_dairy_batch(L, S, B[:-1]),
            "long masses": lambda: se.check_dairy_batch(L, S, B + [0, 0]),
            "off grid designated": lambda: se.check_designated_dairy_batch(L, S, off),
            "1000 kg designated": lambda: se.check_designated_dairy_batch(
                L, S, [m / 10 for m in B], batch=1000),
            "swapped designated": lambda: se.check_designated_dairy_batch(
                L, S, B, [T[2], T[3], T[0], T[1], T[4]]),
            "clash": lambda: se.check_dairy_batch(L, S + [replace(S[0], cost=0)], B + [0], list(T) + [0]),
        }
        for name, fn in rejects.items():
            self.assertFalse(fn(), name)
        self.assertTrue(se.check_dairy_batch(L, S, [m / 10 for m in B], batch=1000))

    def test_preflight_raises(self):
        L, S, T = self.L, self.S, self.T
        bad = replace(L, min_ts=Fraction(1, 5))
        for taus, lim, ss in (([], L, S), (T + [0], L, S), ([-t for t in T], L, S),
                              (T, bad, S), (T + [0], L, S + [replace(S[0], cost=0)])):
            with self.assertRaises(ValueError):
                se.build_dairy_scale_lp(lim, ss, taus)
            with self.assertRaises(ValueError):
                se.dairy_batch_failures(lim, ss, list(se.SILO_SHEET) + [0] * (len(ss) - 5), taus)

    def test_case_b_lot_mass_closed(self):
        for s in self.S:
            lot = se.fat_min_lot(s)
            self.assertEqual(sum(lot), 1)
            self.assertTrue(all(lo <= v <= hi for v, (lo, hi) in zip(lot, (s.fat, s.msnf, s.water))))


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase6Pipeline(unittest.TestCase):
    """SPEC.md §9 exact targets, byte identity across all four witness files."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P6_a.lean"
        cls.out = se.run_pipeline_phase6(DAIRY_CSV, cls.path)
        cls.text = cls.path.read_text(encoding="utf-8")

    def test_eight_exact_targets(self):
        o = self.out
        self.assertEqual(o["nominal_obj"], Fraction(115159, 254450))
        self.assertEqual(o["box_obj"], Fraction(36637127, 75256000))
        self.assertEqual(o["box_por"], Fraction(13118225223, 382977784000))
        self.assertEqual(o["slab_obj"], Fraction(7153, 15300))
        self.assertEqual(o["slab_por"], Fraction(1162963, 77861700))
        self.assertEqual(o["saving"], Fraction(222418751, 11514168000))
        self.assertEqual(o["box_failed_rows"], [8])
        self.assertTrue(o["tight_slab_ok"])
        self.assertGreater(sum(o["tight_ray"]), 0)
        self.assertEqual(o["scale_obj"], Fraction(2749464859, 5868500000))
        self.assertTrue(o["exact_domain"])
        self.assertEqual(o["silo_cost"], Fraction(58567, 125000))
        self.assertEqual(o["case_b_fat"], Fraction(1847203, 61068000))
        self.assertLess(o["case_b_fat"], Fraction(13, 400))

    def test_cases_c_d(self):
        self.assertGreater(sum(self.out["case_c_ray"]), 0)
        self.assertEqual(self.out["case_d_failed_rows"], [2, 3, 4])

    def test_emitted_text(self):
        for needle in ("def checkDesignatedDairyPoR (rob nom : PrimalDualCert) : Bool :=",
                       "checkDairySlabPoR Ldairy streams5 nomsDairy rob nom",
                       "theorem dairy_designated_por_certified", "21 CFR 131.110"):
            self.assertIn(needle, self.text)
        for bad in ("sorry", "native_decide", "ofReduceBool", "admit"):
            self.assertNotIn(bad, self.text)

    def test_dairy_module_imports(self):
        text = (REPO / "RobustFormulation" / "DairyStandardization.lean").read_text(encoding="utf-8")
        imports = [l for l in text.splitlines() if l.startswith("import ")]
        self.assertEqual(imports, ["import RobustFormulation.SlabCore",
                                   "import RobustFormulation.Checker"])
        for banned in ("FSISLimits", "IngredientBox"):
            self.assertNotIn(banned, text)
        for mod in ("BoxRobust", "RobustLP", "CoupledSimplex", "ResidualSlab",
                    "OperationalMargins", "Witnesses", "Regressions"):
            self.assertNotIn(f"RobustFormulation.{mod}", text)

    def test_regeneration_byte_identical_all_four(self):
        jobs = (("Witnesses.lean", lambda o: se.run_pipeline(GOOD_CSV, o)),
                ("Phase4Witnesses.lean", lambda o: se.run_pipeline_phase4(GOOD_CSV, o)),
                ("Phase5Witnesses.lean", lambda o: se.run_pipeline_phase5(P5_CSV, o, v1_csv=GOOD_CSV)),
                ("Phase6Witnesses.lean", lambda o: se.run_pipeline_phase6(DAIRY_CSV, o)))
        for name, fn in jobs:
            a, b = Path(_TMP.name) / f"p6g1_{name}", Path(_TMP.name) / f"p6g2_{name}"
            fn(a)
            fn(b)
            self.assertEqual(a.read_bytes(), b.read_bytes(), name)
            self.assertEqual(a.read_bytes(), (REPO / "RobustFormulation" / name).read_bytes(), name)


class Phase6Gate3(unittest.TestCase):
    """audits/phase-6/Phase6-Claude-Remediation.md Track B2 (Python side)."""

    @classmethod
    def setUpClass(cls):
        cls.S = se.load_dairy_streams(DAIRY_CSV)
        cls.L = se.DEFAULT_DAIRY_LIMITS
        cls.B = list(se.SILO_SHEET)

    def last(self, s):
        return self.S[:4] + [s]

    # P6-01 -----------------------------------------------------------------
    def test_p601_designation_binds_everything(self):
        L, S = self.L, self.S
        raw, skim, cream, conc, powder = S
        permuted = [raw, skim, powder, conc, cream]
        relaxed = replace(L, min_fat=Fraction(32, 1000), min_ts=Fraction(119, 1000))
        split = [9387, 482, 5, 26, 100]
        bad = {
            "permuted a": (L, permuted, [9280, 667, 0, 40, 13]),
            "permuted b": (L, permuted, [9206, 747, 10, 18, 19]),
            "duplicate skim slot 5": (L, self.last(skim), split),
            "trailing-space alias": (L, self.last(replace(skim, name="raw_milk ")), split),
            "relaxed limits": (relaxed, S, self.B),
        }
        for name, (lim, ss, m) in bad.items():
            self.assertFalse(se.check_designated_dairy_batch(lim, ss, m), name)
        # Tier 1 stays generic.
        self.assertTrue(se.check_dairy_batch(relaxed, S, self.B))
        self.assertTrue(se.check_dairy_batch(L, permuted, [9280, 667, 0, 40, 13]))
        self.assertTrue(se.check_designated_dairy_batch(L, S, self.B))

    def test_p601_frozen_tier(self):
        S = self.S
        self.assertEqual(tuple(S), se.FROZEN_DAIRY_STREAMS)
        self.assertTrue(se.check_frozen_dairy_silo_sheet(S, se.SILO_SHEET))
        # A substituted cream (same intervals, different supplier price) passes the designated
        # tier but cannot impersonate the frozen benchmark.
        swapped = S[:2] + [replace(S[2], cost=Fraction(1))] + S[3:]
        self.assertTrue(se.check_designated_dairy_batch(self.L, swapped, self.B))
        self.assertFalse(se.check_frozen_dairy_silo_sheet(swapped, self.B))
        narrowed = S[:2] + [replace(S[2], fat=(Fraction(40, 100), Fraction(41, 100)))] + S[3:]
        self.assertFalse(se.check_frozen_dairy_silo_sheet(narrowed, self.B))
        self.assertFalse(se.check_frozen_dairy_silo_sheet(S, [9387, 582, 5, 25, 1]))
        self.assertFalse(se.check_frozen_dairy_silo_sheet(S, self.B[:4]))

    # P6-02 -----------------------------------------------------------------
    def test_p602_unknown_and_implausible_roles(self):
        L, S = self.L, self.S
        diluted = [9387, 562, 5, 36, 10]
        streams = {"unknown addedWater": replace(se.ADDED_WATER, role="addedWater"),
                   "unknown whey": replace(S[4], role="whey"),
                   "wetPowder": replace(se.ADDED_WATER, role="nfdm"),
                   "6% NFDM": replace(S[4], water=(Fraction(3, 100), Fraction(6, 100)))}
        taus = list(se.DEFAULT_DAIRY_TAUS)
        for name, s in streams.items():
            ss = self.last(s)
            self.assertFalse(se.dairy_line_valid(s), name)
            self.assertFalse(se.check_dairy_batch(L, ss, diluted), name)
            self.assertFalse(se.check_designated_dairy_batch(L, ss, diluted), name)
            for fn in (lambda: se.build_dairy_lp(L, ss), lambda: se.build_dairy_lp(L, ss, box=True),
                       lambda: se.build_dairy_scale_lp(L, ss, taus),
                       lambda: se.dairy_batch_failures(L, ss, diluted)):
                with self.assertRaises(ValueError, msg=name):
                    fn()
        self.assertTrue(se.dairy_line_valid(se.ADDED_WATER))
        self.assertTrue(all(se.dairy_role_plausible(s) for s in S))
        d_lp = se.build_dairy_lp(L, S + [se.ADDED_WATER])
        lhs = se.mat_vec(d_lp.A, list(se.CASE_D_DAIRY))
        self.assertEqual([i for i in range(se.DAIRY_M) if lhs[i] < d_lp.b[i]], [2, 3, 4])

    # P6-03 / P6-G01 ----------------------------------------------------------
    def test_p603_constants_immutable(self):
        for const in (se.DEFAULT_DAIRY_TAUS, se.SILO_SHEET, se.CASE_D_DAIRY):
            self.assertIsInstance(const, tuple)
            with self.assertRaises(TypeError):
                const[0] = Fraction(0)
            with self.assertRaises(TypeError):
                const[:] = [Fraction(0)] * len(const)
        for mapping in (se.DAIRY_K, se.DAIRY_ROLES):
            with self.assertRaises(TypeError):
                mapping["fat"] = "x"
            with self.assertRaises(TypeError):
                del mapping[next(iter(mapping))]
        with self.assertRaises(TypeError):
            se.DAIRY_K["fat"][0] = Fraction(0)

    def test_p603_zero_taus_and_caller_copies(self):
        L, S = self.L, self.S
        risky = [9386, 583, 5, 26, 0]
        self.assertFalse(se.check_designated_dairy_batch(L, S, risky, [0] * 5))
        self.assertTrue(se.check_dairy_batch(L, S, risky, [0] * 5))
        for _ in range(3):
            copy = list(se.DEFAULT_DAIRY_TAUS)
            copy[:] = [Fraction(0)] * 5
            masses = list(risky)
            self.assertFalse(se.check_designated_dairy_batch(L, S, masses))
            self.assertEqual(masses, risky)
        self.assertTrue(se.check_designated_dairy_batch(L, S, se.SILO_SHEET))

    # P6-04 / P6-G02 ----------------------------------------------------------
    def test_p604_exact_fractions_any_precision(self):
        tiny = "0.0370000000000000000000000000001"
        under = "0.0369999999999999999999999999999"

        def nominal(v):
            return set_field(0, "fat_nom", v)

        def point(rows):
            for f, v in (("fat", tiny), ("msnf", "0.0865"), ("water", "0.8765")):
                rows[0][f"{f}_min"] = rows[0][f"{f}_nom"] = rows[0][f"{f}_max"] = v
            return rows

        def touch(rows):  # singleton at the upper corner: sum(max) == 1
            for f in ("fat", "msnf", "water"):
                rows[0][f"{f}_min"], rows[0][f"{f}_max"] = "0", rows[0][f"{f}_nom"]
            return rows

        def corner(rows):  # sum(min) == 1
            for f in ("fat", "msnf", "water"):
                rows[0][f"{f}_min"] = rows[0][f"{f}_nom"]
            return rows
        bad = [write_dairy_variant(e) for e in (nominal(tiny), nominal(under), point,
                                                nominal("0.0371"))]
        good = [write_dairy_variant(e) for e in (touch, corner)]
        for prec in (4, 28, 50):
            with decimal.localcontext() as ctx:
                ctx.prec = prec
                for path in bad:
                    with self.assertRaises(ValueError, msg=f"prec={prec} {path.name}"):
                        se.validate_dairy_csv(path)
                for path in good:
                    se.validate_dairy_csv(path)

    # P6-05a ------------------------------------------------------------------
    def test_p605_closed_chute(self):
        L, S = self.L, self.S
        open_chute = [9387, 582, 5, 25, 1]
        one_kg = list(se.DEFAULT_DAIRY_TAUS[:4]) + [Fraction(1, 10000)]
        self.assertFalse(se.check_designated_dairy_batch(L, S, open_chute))
        self.assertFalse(se.check_frozen_dairy_silo_sheet(S, open_chute))
        self.assertEqual(se.dairy_batch_failures(L, S, open_chute, one_kg), [5, 6, 8])

    # P6-07 -------------------------------------------------------------------
    def test_p607_identifier_grammar(self):
        for bad in ("raw\\x5fmilk", 'raw"milk', " raw_milk", "raw_milk ", "raw\nmilk",
                    "raw\x01milk", "raw\x7fmilk", ""):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.validate_dairy_csv(write_dairy_variant(set_field(0, "stream", bad)))

        def nfc(rows):
            rows[0]["stream"], rows[1]["stream"] = "caf\u00e9", "cafe\u0301"
            return rows
        with self.assertRaises(ValueError):
            se.validate_dairy_csv(write_dairy_variant(nfc))

    def test_p607_lean_str_and_trimmed_duplicates(self):
        self.assertEqual(se.lean_str("raw\\x5fmilk"), r'"raw\\x5fmilk"')
        self.assertEqual(se.lean_str('a"b\n\t\x01\x7f\u00e9\u0101'),
                         r'"a\"b\n\t\x01\x7f\xe9\u0101"')
        s = replace(self.S[0], name='raw"\\milk')
        self.assertIn(r'"raw\"\\milk"', se.lean_dairy(s))
        raw = self.S[0]
        self.assertFalse(se.dairy_duplicates_consistent([raw, replace(raw, name="raw_milk ",
                                                                      cost=Fraction(1, 10))]))
        self.assertTrue(se.dairy_duplicates_consistent([raw, replace(raw, name="raw_milk\t")]))
        self.assertFalse(se.dairy_line_valid(replace(raw, name=" \t ")))
        self.assertTrue(se.dairy_names_trimmed_distinct(self.S))
        self.assertFalse(se.dairy_names_trimmed_distinct([raw, replace(raw, name=" raw_milk")]))


CPG_CSV = REPO / "data" / "cpg_bar_ingredients.csv"


def write_cpg_variant(edit) -> Path:
    with CPG_CSV.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        fields = reader.fieldnames
        rows = list(reader)
    rows = edit(rows)
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"cpg_variant_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    return tmp


class Phase7Ingestion(unittest.TestCase):
    """CPG CSV contract, immutability and Lean-parity preflight (no solver needed)."""

    @classmethod
    def setUpClass(cls):
        cls.S = se.load_cpg_ingredients(CPG_CSV)
        cls.L = se.DEFAULT_CPG_LIMITS
        cls.T = list(se.DEFAULT_CPG_TAUS)
        cls.B = list(se.CPG_BATCH_SHEET)

    def test_csv_loads_and_matches_frozen(self):
        self.assertEqual([s.name for s in self.S],
                         ["rolled_oats", "chicory_inulin", "oat_hull_fiber", "cocoa_powder",
                          "almond_butter", "brown_rice_syrup", "sea_salt"])
        self.assertEqual(tuple(s.role for s in self.S), se.CANONICAL_CPG_ROLES)
        self.assertTrue(all(sum(s.nominal) + s.residual_nom == 1 for s in self.S))
        self.assertTrue(all(se.cpg_line_valid(s) for s in self.S))
        self.assertEqual(tuple(self.S), se.FROZEN_CPG_INGREDIENTS)

    def test_csv_rejections(self):
        cases = {"closure": set_field(0, "unsat_fat_nom", "0.054"),
                 "min > nom": set_field(0, "protein_min", "0.140"),
                 "> 1": set_field(6, "residual_max", "1.2"),
                 "cost": set_field(0, "cost_per_kg", "-1"),
                 "role": set_field(0, "role", "whey"),
                 "duplicate": set_field(1, "ingredient", "rolled_oats"),
                 "number": set_field(0, "moisture_nom", "abc"),
                 "sodium over ash": set_field(6, "sodium_max", "0.995")}
        for name, edit in cases.items():
            with self.assertRaises(ValueError, msg=name):
                se.validate_cpg_csv(write_cpg_variant(lambda rows, e=edit: e(rows)))

    def test_identifier_grammar(self):
        for bad in ("rolled\\x5foats", 'rolled"oats', " rolled_oats", "rolled_oats ",
                    "rolled\noats", "rolled\x01oats", "rolled\x7foats", ""):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.validate_cpg_csv(write_cpg_variant(set_field(0, "ingredient", bad)))

        def nfc(rows):
            rows[0]["ingredient"], rows[1]["ingredient"] = "caf\u00e9", "cafe\u0301"
            return rows
        with self.assertRaises(ValueError):
            se.validate_cpg_csv(write_cpg_variant(nfc))
        self.assertIn(r'"rolled\"\\oats"', se.lean_cpg(replace(self.S[0], name='rolled"\\oats')))

    def test_decimal_precision_invariance(self):
        tiny = set_field(0, "unsat_fat_nom", "0.053000000000000000000000000000000001")

        def balanced(rows):
            rows[0]["unsat_fat_nom"] = "0.053000000000000000000000000000000001"
            rows[0]["sat_fat_nom"] = "0.011999999999999999999999999999999999"
            return rows
        bad, good = write_cpg_variant(tiny), write_cpg_variant(balanced)
        for prec in (4, 28, 50):
            with decimal.localcontext() as ctx:
                ctx.prec = prec
                with self.assertRaises(ValueError, msg=f"prec={prec}"):
                    se.validate_cpg_csv(bad)
                se.validate_cpg_csv(good)
                self.assertEqual(tuple(se.load_cpg_ingredients(CPG_CSV)), se.FROZEN_CPG_INGREDIENTS)

    def test_constants_immutable(self):
        from dataclasses import FrozenInstanceError
        with self.assertRaises(TypeError):
            se.CPG_ROLES["whey"] = "whey"
        with self.assertRaises(TypeError):
            se.CPG_K["fat"] = ()
        for v in se.CPG_K.values():
            self.assertIsInstance(v, tuple)
        for const in (se.DEFAULT_CPG_TAUS, se.CPG_BATCH_SHEET, se.CASE_D_CPG, se.FROZEN_CPG_INGREDIENTS,
                      se.CANONICAL_CPG_ROLES, *se.CASE_D_CPG):
            self.assertIsInstance(const, tuple)
        for obj, field in ((se.DEFAULT_CPG_LABEL, "calories"), (se.DEFAULT_CPG_LIMITS, "min_salt"),
                           (se.FROZEN_CPG_INGREDIENTS[0], "cost")):
            with self.assertRaises(FrozenInstanceError):
                setattr(obj, field, Fraction(0))
        self.assertIsInstance(se.FROZEN_CPG_INGREDIENTS[0].comp, tuple)

    def test_label_grid(self):
        lab = se.DEFAULT_CPG_LABEL
        self.assertTrue(se.cpg_label_valid(lab))
        self.assertTrue(se.cpg_label_valid(replace(lab, calories=Fraction(25))))
        for bad in (dict(calories=27), dict(calories=125), dict(calories=123),
                    dict(total_fat=Fraction("2.3")), dict(sat_fat=Fraction(3)),
                    dict(sodium_mg=117), dict(sodium_mg=145), dict(fiber=Fraction("5.6")),
                    dict(serving=0)):
            self.assertFalse(se.cpg_label_valid(replace(lab, **{k: Fraction(v) for k, v in bad.items()})),
                             bad)
        self.assertTrue(se.cpg_limits_valid(self.L))
        self.assertFalse(se.cpg_limits_valid(replace(self.L, label=replace(lab, calories=Fraction(27)))))
        self.assertFalse(se.cpg_limits_valid(replace(self.L, min_salt=Fraction(1, 50))))

    def test_line_and_duplicates(self):
        oats, salt = self.S[0], self.S[6]
        self.assertFalse(se.cpg_line_valid(replace(salt, sodium=(Fraction("0.385"), Fraction("0.995")))))
        self.assertFalse(se.cpg_line_valid(replace(oats, residual=(Fraction(1, 2), Fraction(3, 5)))))
        self.assertFalse(se.cpg_line_valid(replace(oats, residual=(Fraction(0), Fraction(1, 1000)),
                                                   comp=oats.comp[:3] + ((Fraction(2, 5), Fraction(47, 100)),)
                                                   + oats.comp[4:])))
        self.assertFalse(se.cpg_line_valid(replace(oats, name=" \t ")))
        self.assertFalse(se.cpg_line_valid(replace(oats, role="whey")))
        pad = replace(oats, name="rolled_oats ")
        self.assertTrue(se.cpg_duplicates_consistent([oats, pad]))
        self.assertFalse(se.cpg_duplicates_consistent([oats, replace(pad, cost=Fraction(1, 10))]))
        self.assertTrue(se.cpg_names_trimmed_distinct(self.S))
        self.assertFalse(se.cpg_names_trimmed_distinct(self.S + [pad]))

    def test_batch_tiers_and_rejections(self):
        L, S, T, B = self.L, self.S, self.T, self.B
        self.assertEqual(sum(B), 500)
        self.assertTrue(se.check_cpg_batch(L, S, B))
        self.assertTrue(se.check_designated_cpg_batch(L, S, B))
        self.assertTrue(se.check_frozen_cpg_batch_sheet(S, B))
        self.assertEqual(se.cpg_batch_failures(L, S, B), [])
        pad = replace(S[0], name="rolled_oats ")
        off = [Fraction("290.35"), Fraction("17.25")] + B[2:]
        neg = [Fraction(293)] + B[1:6] + [Fraction("-0.1")]
        perm = [S[1], S[0]] + S[2:]
        rejects = {
            "negative taus": lambda: se.check_cpg_batch(L, S, B, [-t for t in T]),
            "negative batch": lambda: se.check_cpg_batch(L, S, B, batch=-500),
            "negative masses": lambda: se.check_cpg_batch(L, S, neg),
            "short taus": lambda: se.check_cpg_batch(L, S, B, T[:-1]),
            "long masses": lambda: se.check_cpg_batch(L, S, B + [0]),
            "short masses": lambda: se.check_cpg_batch(L, S, B[:-1]),
            "off grid designated": lambda: se.check_designated_cpg_batch(L, S, off),
            "off grid frozen": lambda: se.check_frozen_cpg_batch_sheet(S, off),
            "permuted designated": lambda: se.check_designated_cpg_batch(L, perm, [B[1], B[0]] + B[2:]),
            "relaxed designated": lambda: se.check_designated_cpg_batch(
                replace(L, min_grain=Fraction(39, 100)), S, B),
            "swapped designated": lambda: se.check_designated_cpg_batch(L, S, B, T[::-1]),
            "alias designated": lambda: se.check_designated_cpg_batch(
                L, S[:6] + [replace(S[6], name="rolled_oats ")], B),
            "alias frozen": lambda: se.check_frozen_cpg_batch_sheet(S + [pad], B + [0]),
            "clash generic": lambda: se.check_cpg_batch(L, S + [replace(pad, cost=Fraction(1, 10))],
                                                        B + [0], list(T) + [Fraction(1, 1000)]),
        }
        for name, fn in rejects.items():
            self.assertFalse(fn(), name)
        self.assertEqual(sum(off), 500)
        self.assertTrue(se.check_cpg_batch(replace(L, min_grain=Fraction(39, 100)), S, B))
        self.assertTrue(se.cpg_batch_inputs_valid(L, S + [pad], B + [0], list(T) + [Fraction(1, 1000)], 500))

    def test_preflight_raises(self):
        L, S, T, B = self.L, self.S, self.T, self.B
        bad = replace(L, label=replace(L.label, sodium_mg=Fraction(117)))
        for taus, lim, ss in ((T[:-1], L, S), (T + [0], L, S), ([-t for t in T], L, S),
                              (T, bad, S), (T + [0], L, S + [replace(S[0], cost=Fraction(0))])):
            with self.assertRaises(ValueError):
                se.build_cpg_scale_lp(lim, ss, taus)
            with self.assertRaises(ValueError):
                se.cpg_batch_failures(lim, ss, B + [0] * (len(ss) - 7), taus)

    def test_fiber_minimal_lots(self):
        for s in self.S:
            lot = se.min_fiber_lot(s)
            self.assertTrue(all(lo <= v <= hi for v, (lo, hi) in zip(lot, s.comp)))
            self.assertTrue(1 - s.residual[1] <= sum(lot) <= 1 - s.residual[0])

    def test_cpg_module_imports(self):
        text = (REPO / "RobustFormulation" / "CpgLabeling.lean").read_text(encoding="utf-8")
        imports = [l for l in text.splitlines() if l.startswith("import ")]
        self.assertEqual(imports, ["import RobustFormulation.SlabCore",
                                   "import RobustFormulation.Checker"])
        for banned in ("FSISLimits", "IngredientBox", "DairyLimits", "DairyStream", "Witnesses",
                       "Phase6Witnesses"):
            self.assertNotIn(banned, text)
        for mod in ("BoxRobust", "RobustLP", "CoupledSimplex", "ResidualSlab", "OperationalMargins",
                    "DairyStandardization", "Regressions"):
            self.assertNotIn(f"RobustFormulation.{mod}", text)
        for bad in ("sorry", "native_decide", "ofReduceBool", "admit"):
            self.assertNotIn(bad, text)


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase7Pipeline(unittest.TestCase):
    """SPEC.md §10 exact targets, byte identity across all five witness files."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P7_a.lean"
        cls.out = se.run_pipeline_phase7(CPG_CSV, cls.path)
        cls.text = cls.path.read_text(encoding="utf-8")

    def test_ten_exact_targets(self):
        o = self.out
        self.assertEqual(o["nominal_obj"], Fraction(852307, 380000))
        self.assertEqual(o["box_obj"], Fraction(8435529, 3595000))
        self.assertEqual(o["box_por"], Fraction(28291471, 273220000))
        self.assertEqual(o["slab_obj"], Fraction(2111917, 907200))
        self.assertEqual(o["slab_por"], Fraction(36644437, 430920000))
        self.assertEqual(o["saving"], Fraction(301851469, 16306920000))
        self.assertEqual(o["box_failed_rows"], [9])
        self.assertGreater(sum(o["tight_ray"]), 0)
        self.assertEqual(o["tight_obj"], Fraction(9915709, 3546250))
        self.assertEqual(o["scale_obj"], Fraction(156080833029, 65590000000))
        self.assertTrue(o["exact_domain"])
        self.assertEqual(o["batch_cost"], Fraction(119137, 50000))
        self.assertEqual(o["worst_protein"], Fraction(800172, 250025))
        self.assertEqual(o["worst_protein"] - Fraction(16, 5), Fraction(92, 250025))
        self.assertEqual(list(o["slab_x"]), [Fraction(661, 1120), Fraction(29833, 907200), Fraction(2, 25),
                                       Fraction(1, 20), Fraction(1, 50), Fraction(11, 50),
                                       Fraction(899, 129600)])

    def test_cases(self):
        o = self.out
        self.assertEqual(o["b1_obj"], Fraction(1689449, 760000))
        self.assertEqual(o["b1_fiber"], Fraction(28, 5))
        self.assertEqual(o["b2_fiber"], Fraction(382949, 76000))
        self.assertEqual(o["slab_fiber"], Fraction(6))
        self.assertGreater(sum(o["case_c_ray"]), 0)
        self.assertEqual(o["case_d_failed_rows"], [[8, 10, 11, 16, 17], [10, 11]])

    def test_emitted_text(self):
        for needle in ("def checkDesignatedCpgPoR (rob nom : PrimalDualCert) : Bool :=",
                       "checkCpgSlabPoR Lcpg bars7 nomsCpg rob nom",
                       "theorem cpg_designated_por_certified", "theorem cpg_batch_sound",
                       "0.368 mg per bar", "def checkFrozenCpgBatchSheet", "21 CFR 101.9"):
            self.assertIn(needle, self.text)
        for bad in ("sorry", "native_decide", "ofReduceBool", "admit", "@@"):
            self.assertNotIn(bad, self.text)

    def test_regeneration_byte_identical_all_five(self):
        jobs = (("Witnesses.lean", lambda o: se.run_pipeline(GOOD_CSV, o)),
                ("Phase4Witnesses.lean", lambda o: se.run_pipeline_phase4(GOOD_CSV, o)),
                ("Phase5Witnesses.lean", lambda o: se.run_pipeline_phase5(P5_CSV, o, v1_csv=GOOD_CSV)),
                ("Phase6Witnesses.lean", lambda o: se.run_pipeline_phase6(DAIRY_CSV, o)),
                ("Phase7Witnesses.lean", lambda o: se.run_pipeline_phase7(CPG_CSV, o)))
        for name, fn in jobs:
            a, b = Path(_TMP.name) / f"p7g1_{name}", Path(_TMP.name) / f"p7g2_{name}"
            fn(a)
            fn(b)
            self.assertEqual(a.read_bytes(), b.read_bytes(), name)
            self.assertEqual(a.read_bytes(), (REPO / "RobustFormulation" / name).read_bytes(), name)


def write_cpg_text(edit) -> Path:
    text = CPG_CSV.read_text(encoding="utf-8")
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"cpg_text_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        handle.write(edit(text))
    return tmp


F = Fraction
CPG_RISKY = [F(2904, 10), F(173, 10), F(393, 10), F(288, 10), F(106, 10), F(111), F(26, 10)]
CPG_MISS = [F(2899, 10), F(178, 10), F(398, 10), F(283, 10), F(101, 10), F(1115, 10), F(265, 100)]
CPG_LOW_LOTS = (
    ((F(53, 1000), F(3, 250), F(14, 125), F(147, 250), F(1, 25), F(3, 50), F(23, 200)), F(1, 10000)),
    ((0, 0, 0, F(2, 25), F(43, 50), 0, F(9, 200)), F(1, 2000)),
    ((0, 0, F(1, 100), F(1, 25), F(1, 50), F(21, 25), F(13, 200)), F(1, 2500)),
    ((F(1, 20), F(9, 100), F(17, 100), F(51, 200), F(7, 100), F(53, 200), F(9, 200)), F(1, 5000)),
    ((F(99, 200), F(9, 200), F(7, 40), F(1, 8), F(3, 200), F(17, 200), F(3, 100)), F(1, 5000)),
    ((0, 0, F(1, 200), F(39, 50), 0, 0, F(41, 200)), F(1, 1250)),
    ((0, 0, 0, 0, 0, 0, F(1, 200)), F(39, 100)),
)
REP_PANEL = se.CpgLabel(F(40), F(120), F(5, 2), F(1, 2), F(7), F(4), F(95))


class Phase7Gate3(unittest.TestCase):
    """Phase 7 Gate 3 remediation (audits/phase-7/Phase7-Claude-Remediation.md, Tracks A-C)."""

    @classmethod
    def setUpClass(cls):
        cls.S = se.load_cpg_ingredients(CPG_CSV)
        cls.L = se.DEFAULT_CPG_LIMITS
        cls.B = list(se.CPG_BATCH_SHEET)

    # P7-01 / P7-G02 ----------------------------------------------------------
    def test_p701_shape_guards(self):
        L, S = self.L, self.S
        salt8 = replace(S[6], comp=S[6].comp + ((F(0), F(0)),))
        inulin6 = replace(S[1], comp=S[1].comp[:6])
        for ss in (S[:6] + [salt8], [S[0], inulin6] + S[2:]):
            self.assertFalse(se.cpg_line_valid(ss[6] if ss[6] is salt8 else ss[1]))
            self.assertFalse(se.check_cpg_batch(L, ss, CPG_RISKY))
            self.assertFalse(se.check_designated_cpg_batch(L, ss, CPG_RISKY))
            self.assertFalse(se.check_frozen_cpg_batch_sheet(ss, CPG_RISKY))
            with self.assertRaises(ValueError):
                se.build_cpg_lp(L, ss)
            with self.assertRaises(ValueError):
                se.build_cpg_scale_lp(L, ss, se.DEFAULT_CPG_TAUS)
            with self.assertRaises(ValueError):
                se.cpg_batch_failures(L, ss, CPG_RISKY)
        with self.assertRaises(ValueError):
            se.cpg_slab(salt8)

    def test_p701_real_row15_miss_preserved(self):
        self.assertEqual(se.cpg_batch_failures(self.L, self.S, CPG_RISKY), [15])
        self.assertFalse(se.check_frozen_cpg_batch_sheet(self.S, CPG_RISKY))
        self.assertTrue(all(abs(a - b) <= 500 * t
                            for a, b, t in zip(CPG_RISKY, CPG_MISS, se.DEFAULT_CPG_TAUS)))
        xs = [m / sum(CPG_MISS) for m in CPG_MISS]
        v = se.cpg_rep_values(se.DEFAULT_CPG_LABEL, xs, [c for c, _ in CPG_LOW_LOTS],
                              [n for _, n in CPG_LOW_LOTS])
        self.assertEqual(v["prot"], F(800056, 250025))
        self.assertLess(v["prot"], F(16, 5))

    def test_p7g02_interval_arity_no_crash(self):
        oats = self.S[0]
        bad = [replace(oats, residual=(F(0),)), replace(oats, residual=(F(0), F(1, 50), F(1, 40))),
               replace(oats, sodium=(F(0),)), replace(oats, comp=((F(0),),) + oats.comp[1:]),
               replace(oats, comp=((F(0), F(0), F(0)),) + oats.comp[1:]), replace(oats, comp=None)]
        for s in bad:
            self.assertFalse(se.cpg_line_valid(s))
        with self.assertRaises(ValueError):
            se.nominal_cpg(replace(oats, nominal=oats.nominal[:6]))
        with self.assertRaises(ValueError):
            se.nominal_cpg(replace(oats, nominal=(F(2),) + oats.nominal[1:]))
        with self.assertRaises(ValueError):
            se.nominal_cpg(replace(oats, sodium_nom=F(-1)))
        for k in ((1,) * 5, (1,) * 9):
            for fn in (se.g_slab_upper, se.g_slab_lower, se.g_box_upper, se.g_box_lower):
                with self.assertRaises(ValueError):
                    fn(k, oats)
        self.assertEqual(se.g_slab_upper(se.CPG_K["prot"], oats), F(21, 125))

    # P7-05 -------------------------------------------------------------------
    def test_p705_no_live_dict(self):
        for obj in (se.DEFAULT_CPG_LABEL, se.DEFAULT_CPG_LIMITS, se.FROZEN_CPG_INGREDIENTS[0]):
            with self.assertRaises(TypeError):
                vars(obj)
            self.assertFalse(hasattr(obj, "__dict__"))
        lab = replace(se.DEFAULT_CPG_LABEL, calories=F(110))
        self.assertEqual(lab.calories, 110)
        self.assertEqual(se.DEFAULT_CPG_LABEL.calories, 120)
        lim = replace(se.DEFAULT_CPG_LIMITS, min_grain=F(39, 100))
        self.assertNotEqual(lim, se.DEFAULT_CPG_LIMITS)
        self.assertEqual(replace(self.S[0]), se.FROZEN_CPG_INGREDIENTS[0])
        self.assertEqual(hash(se.DEFAULT_CPG_LIMITS), hash(replace(se.DEFAULT_CPG_LIMITS)))

    # P7-02a / P7-02b ---------------------------------------------------------
    def test_p702_representative_rounding(self):
        S = self.S
        xs = [m / 500 for m in self.B]
        comps, nas = [s.nominal for s in S], [s.sodium_nom for s in S]
        v = se.cpg_rep_values(se.DEFAULT_CPG_LABEL, xs, comps, nas)
        self.assertEqual((v["kcal"], v["fat"], v["sfat"], v["fib"], v["prot"], v["na"]),
                         (F(621319, 5000), F(57279, 25000), F(8202, 15625), F(35379, 5000),
                          F(249817, 62500), F(11641, 125)))
        self.assertEqual(se.cpg_rep_rounding_failures(se.DEFAULT_CPG_LABEL, S, xs, comps, nas),
                         ["sfat", "fib", "na"])
        self.assertTrue(se.cpg_rep_rounding_valid(REP_PANEL, S, xs, comps, nas))
        b1_x = [F(48333, 76000), F(0), F(1019, 15200), F(1, 20), F(1, 50), F(11, 50), F(7, 1000)]
        b1_label = replace(se.DEFAULT_CPG_LABEL, fiber=F(0))
        self.assertIn("fib", se.cpg_rep_rounding_failures(b1_label, S, b1_x, comps, nas))
        self.assertFalse(se.cpg_rep_rounding_valid(b1_label, S, b1_x, comps, nas))
        self.assertEqual(se.cpg_rep_rounding_failures(
            replace(REP_PANEL, sat_fat=F(3)), S, xs, comps, nas)[0], "label")

    def test_p702_band_edges(self):
        self.assertTrue(se.cpg_calories_matches_rep(115, 120))
        self.assertFalse(se.cpg_calories_matches_rep(125, 120))
        self.assertTrue(se.cpg_calories_matches_rep(F(95, 2), 50))
        self.assertTrue(se.cpg_calories_matches_rep(F(109, 2), 50))
        self.assertTrue(se.cpg_fat_matches_rep(F(1, 2), F(1, 2)))
        self.assertFalse(se.cpg_fat_matches_rep(F(3, 4), F(1, 2)))
        self.assertFalse(se.cpg_gram_matches_rep(F(3, 4), 1))
        self.assertFalse(se.cpg_gram_matches_rep(F(3, 4), 0))
        self.assertTrue(se.cpg_sodium_matches_rep(F(275, 2), 140))
        self.assertFalse(se.cpg_sodium_matches_rep(145, 140))
        self.assertTrue(se.cpg_sodium_matches_rep(145, 150))

    # P7-07a / P7-07b ---------------------------------------------------------
    def test_p707_strict_schema_and_unicode(self):
        variants = {
            "extra header": lambda t: t.replace(",notes\n", ",notes,extra\n", 1),
            "surplus cell": lambda t: t.replace("Synthetic rolled oats crop-year COA bounds",
                                                "Synthetic rolled oats,surplus", 1),
        }
        for name, edit in variants.items():
            with self.assertRaises(ValueError, msg=name):
                se.validate_cpg_csv(write_cpg_text(edit))
        for bad in ("\u200b", "rolled\u200boats", "rolled\u0081oats", "\u00a0", "\u2028"):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.validate_cpg_csv(write_cpg_variant(set_field(0, "ingredient", bad)))
        se.validate_cpg_csv(CPG_CSV)
        se.validate_cpg_csv(write_cpg_variant(set_field(0, "ingredient", "avoine_\u00e9")))


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase7Gate3Pipeline(unittest.TestCase):
    """P7-04 / P7-G01: single-pass template substitution and custom provenance."""

    def test_p704_literal_identifiers_and_provenance(self):
        for name in ("lot_@@nominal_float@@", "lot_@@foo@@"):
            csv_path = write_cpg_variant(set_field(0, "ingredient", name))
            out = Path(_TMP.name) / f"p704_{write_variant.count}.lean"
            se.run_pipeline_phase7(csv_path, out)
            text = out.read_text(encoding="utf-8")
            self.assertIn(f'⟨"{name}", .grainBase', text)
            self.assertIn("CUSTOM CSV, differs from FROZEN_CPG_INGREDIENTS", text)
            self.assertNotIn("from data/cpg_bar_ingredients.csv.", text.splitlines()[0])
        canon = Path(_TMP.name) / "p704_canon.lean"
        se.run_pipeline_phase7(CPG_CSV, canon)
        self.assertEqual(canon.read_bytes(),
                         (REPO / "RobustFormulation" / "Phase7Witnesses.lean").read_bytes())
        self.assertNotIn("CUSTOM CSV", canon.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Phase 8: biosecurity supply-shock ration (SPEC.md §11)
# ---------------------------------------------------------------------------

BIO_CSV = REPO / "data" / "biosecurity_ration_stocks.csv"
WITNESS_FILES = ("Witnesses.lean", "Phase4Witnesses.lean", "Phase5Witnesses.lean",
                 "Phase6Witnesses.lean", "Phase7Witnesses.lean", "Phase8Witnesses.lean")


def write_bio_variant(edit) -> Path:
    with BIO_CSV.open(encoding="utf-8", newline="") as handle:
        reader = csv.DictReader(handle)
        fields = reader.fieldnames
        rows = list(reader)
    rows = edit(rows)
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"bio_variant_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    return tmp


def write_bio_text(edit) -> Path:
    text = BIO_CSV.read_text(encoding="utf-8")
    write_variant.count += 1
    tmp = Path(_TMP.name) / f"bio_text_{write_variant.count}.csv"
    with tmp.open("w", encoding="utf-8", newline="") as handle:
        handle.write(edit(text))
    return tmp


def slab_vertices(s):
    """Every vertex of `SlabBox 5` (box ∩ sum band): at least four coordinates at a bound."""
    import itertools
    lo, hi, s_lo, s_hi = se.bio_slab(s)
    out = []
    for bits in itertools.product((0, 1), repeat=5):
        v = [hi[i] if b else lo[i] for i, b in enumerate(bits)]
        if s_lo <= sum(v, F(0)) <= s_hi:
            out.append(v)
    for i in range(5):
        others = [j for j in range(5) if j != i]
        for bits in itertools.product((0, 1), repeat=4):
            v = [F(0)] * 5
            for j, b in zip(others, bits):
                v[j] = hi[j] if b else lo[j]
            rest = sum(v, F(0))
            for target in (s_lo, s_hi):
                if lo[i] <= target - rest <= hi[i]:
                    w = list(v)
                    w[i] = target - rest
                    out.append(w)
    return out


DEPOT = se.DEFAULT_BIO_DEPOT
SHEET = list(se.BIO_DEPOT_SHEET)


class Phase8Tests(unittest.TestCase):
    """Biosecurity CSV contract, Day-1 Gate-3 guards and Lean-parity mirrors (no solver needed)."""

    @classmethod
    def setUpClass(cls):
        cls.S = se.load_bio_stocks(BIO_CSV)
        cls.L = se.DEFAULT_BIO_LIMITS
        cls.C = list(se.BASELINE_CAPS)

    def test_bio_module_imports(self):
        text = (REPO / "RobustFormulation" / "BiosecurityRation.lean").read_text(encoding="utf-8")
        imports = [l for l in text.splitlines() if l.startswith("import ")]
        self.assertEqual(imports, ["import RobustFormulation.SlabCore",
                                   "import RobustFormulation.Checker"])
        for banned in ("FSISLimits", "IngredientBox", "DairyLimits", "DairyStream", "CpgLimits",
                       "CpgIngredient", "Witnesses", "Phase4Witnesses", "Phase5Witnesses",
                       "Phase6Witnesses", "Phase7Witnesses"):
            self.assertNotIn(banned, text)
        for mod in ("BoxRobust", "RobustLP", "CoupledSimplex", "ResidualSlab", "OperationalMargins",
                    "DairyStandardization", "CpgLabeling", "Regressions"):
            self.assertNotIn(f"RobustFormulation.{mod}", text)
        for name in ("BiosecurityRation.lean", "Phase8Witnesses.lean", "Phase8Regressions.lean"):
            body = (REPO / "RobustFormulation" / name).read_text(encoding="utf-8")
            for bad in ("sorry", "native_decide", "ofReduceBool", "admit"):
                self.assertNotIn(bad, body, name)

    def test_csv_loads_and_matches_frozen(self):
        self.assertEqual([s.name for s in self.S],
                         ["wheat_flour", "cornmeal", "dried_lentils", "fortified_veg_oil",
                          "refined_sugar", "micronutrient_premix", "microbial_protein"])
        self.assertEqual(tuple(s.role for s in self.S), se.CANONICAL_BIO_ROLES)
        self.assertTrue(all(sum(s.nominal) + s.residual_nom == 1 for s in self.S))
        self.assertTrue(all(se.bio_line_valid(self.L, s) for s in self.S))
        self.assertEqual(tuple(self.S), se.FROZEN_BIO_STOCKS)

    def test_csv_rejections(self):
        cases = {"closure": set_field(0, "fat_nom", "0.019"),
                 "min > nom": set_field(0, "protein_min", "0.130"),
                 "> 1": set_field(6, "residual_max", "1.2"),
                 "cost": set_field(0, "cost_per_kg", "-1"),
                 "role": set_field(0, "role", "rice"),
                 "duplicate": set_field(1, "commodity", "wheat_flour"),
                 "number": set_field(0, "moisture_nom", "abc"),
                 "trace order": set_field(0, "don_min", "200"),
                 "trace sign": set_field(3, "vit_a_min", "-1"),
                 "lysine containment": set_field(0, "lysine_max", "100.1"),
                 "aflatoxin 21": set_field(1, "aflatoxin_max", "21"),
                 "don 1001": set_field(0, "don_max", "1001")}
        for name, edit in cases.items():
            with self.assertRaises(ValueError, msg=name):
                se.validate_bio_csv(write_bio_variant(lambda rows, e=edit: e(rows)))
        se.validate_bio_csv(write_bio_variant(set_field(1, "aflatoxin_max", "20")))

    def test_identifier_grammar_and_unicode(self):
        for bad in ("wheat\\x5fflour", 'wheat"flour', " wheat_flour", "wheat_flour ", "wheat\nflour",
                    "wheat\x01flour", "wheat\x7fflour", "", "​", "wheat​flour",
                    "wheat\u0081flour", " ", " "):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.validate_bio_csv(write_bio_variant(set_field(0, "commodity", bad)))

        def nfc(rows):
            rows[0]["commodity"], rows[1]["commodity"] = "café", "café"
            return rows
        with self.assertRaises(ValueError):
            se.validate_bio_csv(write_bio_variant(nfc))
        se.validate_bio_csv(write_bio_variant(set_field(0, "commodity", "farine_é")))
        self.assertIn(r'"wheat\"\\flour"', se.lean_bio(replace(self.S[0], name='wheat"\\flour')))

    def test_strict_schema(self):
        variants = {
            "extra header": lambda t: t.replace(",notes\n", ",notes,extra\n", 1),
            "surplus cell": lambda t: t.replace("Synthetic enriched wheat flour storage and Fusarium DON bounds",
                                                "Synthetic wheat,surplus", 1),
            "missing column": lambda t: t.replace("cost_per_kg,notes", "price,notes", 1),
        }
        for name, edit in variants.items():
            with self.assertRaises(ValueError, msg=name):
                se.validate_bio_csv(write_bio_text(edit))
        se.validate_bio_csv(BIO_CSV)

    def test_decimal_precision_invariance(self):
        def tiny(rows):
            rows[0]["fat_nom"] = "0.018000000000000000000000000000000001"
            return rows

        def balanced(rows):
            rows[0]["fat_nom"] = "0.018000000000000000000000000000000001"
            rows[0]["protein_nom"] = "0.119999999999999999999999999999999999"
            return rows
        bad, good = write_bio_variant(tiny), write_bio_variant(balanced)
        for prec in (4, 28, 50):
            with decimal.localcontext() as ctx:
                ctx.prec = prec
                with self.assertRaises(ValueError):
                    se.validate_bio_csv(bad)
                se.validate_bio_csv(good)

    def test_no_live_dict_and_immutable(self):
        for obj in (se.DEFAULT_BIO_LIMITS, se.DEFAULT_BIO_DEPOT, se.FROZEN_BIO_STOCKS[0]):
            with self.assertRaises(TypeError):
                vars(obj)
            self.assertFalse(hasattr(obj, "__dict__"))
        lim = replace(se.DEFAULT_BIO_LIMITS, max_ration_kg=F(14, 25))
        self.assertEqual(lim.max_ration_kg, F(14, 25))
        self.assertEqual(se.DEFAULT_BIO_LIMITS.max_ration_kg, F(13, 20))
        self.assertEqual(replace(self.S[0]), se.FROZEN_BIO_STOCKS[0])
        self.assertEqual(hash(se.DEFAULT_BIO_LIMITS), hash(replace(se.DEFAULT_BIO_LIMITS)))
        for const in (se.BASELINE_CAPS, se.SHOCK_CAPS, se.RESCUE_CAPS, se.BIO_DEPOT_SHEET,
                      se.DEFAULT_BIO_DEPOT.taus, se.FROZEN_BIO_STOCKS):
            self.assertIsInstance(const, tuple)
        with self.assertRaises(TypeError):
            se.BIO_ROLES["rice"] = "rice"

    def test_shape_guards(self):
        L, S, w = self.L, self.S, self.S[0]
        bad = [replace(w, comp=w.comp[:4]), replace(w, comp=w.comp + ((F(0), F(0)),)),
               replace(w, comp=((F(1, 10), F(0)),) + w.comp[1:]),
               replace(w, comp=((F(0),),) + w.comp[1:]),
               replace(w, comp=((F(0), F(0), F(0)),) + w.comp[1:]), replace(w, comp=None),
               replace(w, residual=(F(0),)), replace(w, residual=(F(0), F(1, 50), F(1, 40))),
               replace(w, traces=w.traces[:3]), replace(w, traces=w.traces + ((F(0), F(0)),)),
               replace(w, traces=((F(3), F(2)),) + w.traces[1:]), replace(w, role="rice")]
        for s in bad:
            self.assertFalse(se.bio_commodity_shape_valid(s))
            self.assertFalse(se.bio_line_valid(L, s))
            ss = [s] + S[1:]
            self.assertEqual(se.evaluate_bio(L, self.C, ss, [F(0)] * 7), "invalid")
            self.assertFalse(se.check_bio_depot_batch(L, self.C, ss, DEPOT, SHEET))
            self.assertFalse(se.check_designated_bio_depot_batch(L, self.C, ss, DEPOT, SHEET))
            self.assertFalse(se.check_frozen_bio_depot_sheet(ss, SHEET))
            with self.assertRaises(ValueError):
                se.build_bio_lp(L, self.C, ss)
            with self.assertRaises(ValueError):
                se.build_bio_scale_lp(L, self.C, ss, DEPOT)
            with self.assertRaises(ValueError):
                se.bio_depot_failures(L, self.C, ss, DEPOT, SHEET)
        for s in bad[:2]:
            with self.assertRaises(ValueError):
                se.bio_slab(s)
        for k in ((1,) * 4, (1,) * 6):
            for fn in (se.b_slab_upper, se.b_slab_lower, se.b_box_upper, se.b_box_lower):
                with self.assertRaises(ValueError):
                    fn(k, w)
        with self.assertRaises(ValueError):
            se.nominal_bio(replace(w, nominal=w.nominal[:4]))
        with self.assertRaises(ValueError):
            se.nominal_bio(replace(w, nominal=(F(2),) + w.nominal[1:]))
        with self.assertRaises(ValueError):
            se.nominal_bio(replace(w, nominal=(F(1, 2),) * 5))
        with self.assertRaises(ValueError):
            se.nominal_bio(replace(w, trace_nom=(F(-1),) + w.trace_nom[1:]))
        self.assertEqual(se.b_slab_upper(se.BIO_K["protein"], w), F(7, 50))

    def test_layer1_quarantine(self):
        L, S = self.L, self.S
        corn = S[1]
        bad = replace(corn, traces=(corn.traces[0], corn.traces[1], se.CASE_D1_AFLATOXIN,
                                    corn.traces[3]))
        self.assertFalse(se.bio_line_valid(L, bad))
        d1 = list(se.CASE_D_BIO[0])
        self.assertEqual(se.evaluate_bio(L, self.C, [S[0], bad] + S[2:], d1), "invalid")
        afl = [s.traces[2][1] for s in S]
        afl[1] = F(35)
        self.assertEqual(se.dot(afl, d1) / sum(d1), F(5027, 276))
        self.assertFalse(se.bio_line_valid(L, replace(S[0], traces=S[0].traces[:2] + ((F(0), F(21)), S[0].traces[3]))))
        self.assertTrue(se.bio_line_valid(L, replace(S[0], traces=S[0].traces[:2] + ((F(0), F(20)), S[0].traces[3]))))
        self.assertFalse(se.bio_line_valid(L, replace(S[0], traces=((F(2), F(101)),) + S[0].traces[1:])))
        self.assertEqual(se.bio_failed_rows(L, self.C, S, se.CASE_D_BIO[1]), [2, 3, 5, 7, 8])
        self.assertEqual(se.bio_failed_rows(L, self.C, S, se.CASE_D_BIO[2]), [8])
        self.assertEqual(se.dot([s.traces[3][1] for s in S], se.CASE_D_BIO[2]), F(76))

    def test_monte_carlo_slab_vertices(self):
        """600 seeded exact checks: the closed-form `SlabBox 5` bound equals the vertex
        maximum (and minimum), and random points of the slab stay inside the bounds."""
        import random
        rng = random.Random(8)
        for it in range(600):
            if it % 2 == 0:
                s = self.S[rng.randrange(7)]
            else:
                lo = [F(rng.randint(0, 15), 100) for _ in range(5)]
                hi = [v + F(rng.randint(0, 15), 100) for v in lo]
                a_lo, a_hi = sum(lo, F(0)), min(sum(hi, F(0)), F(1))
                if a_lo > a_hi:
                    a_hi = a_lo
                x, y = sorted(a_lo + (a_hi - a_lo) * F(rng.randint(0, 20), 20) for _ in range(2))
                s = replace(self.S[0], comp=tuple(zip(lo, hi)), residual=(1 - y, 1 - x))
            k = [F(rng.randint(-9000, 9000)) for _ in range(5)]
            verts = slab_vertices(s)
            self.assertTrue(verts, it)
            vals = [se.dot(k, v) for v in verts]
            self.assertEqual(max(vals), se.b_slab_upper(k, s), it)
            self.assertEqual(min(vals), se.b_slab_lower(k, s), it)
            self.assertLessEqual(se.b_slab_upper(k, s), se.b_box_upper(k, s), it)
            u, v = rng.choice(verts), rng.choice(verts)
            t = F(rng.randint(0, 100), 100)
            p = [t * a + (1 - t) * b for a, b in zip(u, v)]
            lo, hi, s_lo, s_hi = se.bio_slab(s)
            self.assertTrue(all(l <= c <= h for l, c, h in zip(lo, p, hi)) and
                            s_lo <= sum(p, F(0)) <= s_hi, it)
            self.assertLessEqual(se.b_slab_lower(k, s), se.dot(k, p), it)
            self.assertLessEqual(se.dot(k, p), se.b_slab_upper(k, s), it)

    def test_depot_tiers(self):
        L, S, C = self.L, self.S, self.C
        self.assertTrue(se.check_bio_depot_batch(L, C, S, DEPOT, SHEET))
        self.assertTrue(se.check_designated_bio_depot_batch(L, C, S, DEPOT, SHEET))
        self.assertTrue(se.check_frozen_bio_depot_sheet(S, SHEET))
        self.assertEqual(se.bio_depot_failures(L, C, S, DEPOT, SHEET), [])
        sugar = SHEET[:4] + [F(1, 10)] + SHEET[5:]
        premix = SHEET[:5] + [F(1, 100), F(0)]
        for bad in (sugar, premix, SHEET[:6], SHEET + [F(0)]):
            self.assertFalse(se.bio_depot_inputs_valid(L, C, S, DEPOT, bad))
            self.assertFalse(se.check_frozen_bio_depot_sheet(S, bad))
            with self.assertRaises(ValueError):
                se.bio_depot_failures(L, C, S, DEPOT, bad)
        swapped, sheet_sw = [S[1], S[0]] + S[2:], [SHEET[1], SHEET[0]] + SHEET[2:]
        self.assertTrue(se.check_bio_depot_batch(L, C, swapped, DEPOT, sheet_sw))
        self.assertFalse(se.check_designated_bio_depot_batch(L, C, swapped, DEPOT, sheet_sw))
        off_grid = [F(5105, 100)] + SHEET[1:]
        self.assertFalse(se.check_designated_bio_depot_batch(L, C, S, DEPOT, off_grid))
        self.assertFalse(se.check_designated_bio_depot_batch(L, se.RESCUE_CAPS, S, DEPOT, SHEET))
        self.assertFalse(se.check_designated_bio_depot_batch(
            L, C, S, replace(DEPOT, batch_persons=F(999)), SHEET))
        self.assertFalse(se.check_bio_depot_batch(L, C[:6], S, DEPOT, SHEET))
        self.assertFalse(se.check_bio_depot_batch(L, C, S, replace(DEPOT, taus=DEPOT.taus[:6]), SHEET))
        caller = list(SHEET)
        se.check_bio_depot_batch(L, C, S, DEPOT, caller)
        self.assertEqual(caller, SHEET)

    def test_wheat_sensitivity(self):
        don = [s.traces[3][1] for s in self.S]
        corner = [m + 1000 * t for m, t in zip(SHEET, DEPOT.taus)]

        def worst(d):
            m = [corner[0] + d] + corner[1:]
            return se.dot(don, m) / 1000
        self.assertEqual(worst(F(0)), F(5999, 100))
        self.assertLessEqual(worst(F(35, 1000)), 60)
        self.assertGreater(worst(F(36, 1000)), 60)
        self.assertEqual(worst(F(1, 28)), 60)

    def test_compact_shock_ray(self):
        lp = se.build_bio_lp(self.L, se.SHOCK_CAPS, self.S)
        y = list(se.COMPACT_SHOCK_RAY)
        self.assertEqual(len(y), len(lp.b))
        self.assertEqual([sum(y[i] * lp.A[i][j] for i in range(18)) for j in range(7)], [0] * 7)
        self.assertEqual(se.dot(y, lp.b), F(33, 100))

    def test_scale_lp_closed_rows(self):
        lp = se.build_bio_scale_lp(self.L, self.C, self.S, DEPOT)
        base = se.build_bio_lp(self.L, self.C, self.S)
        self.assertEqual(lp.b[15], 0)
        self.assertEqual(lp.b[17], 0)
        self.assertEqual(lp.b[11], base.b[11] + F(1, 1000))
        with self.assertRaises(ValueError):
            se.build_bio_scale_lp(self.L, self.C, self.S, replace(DEPOT, batch_persons=F(0)))
        with self.assertRaises(ValueError):
            se.build_bio_scale_lp(self.L, self.C, self.S, replace(DEPOT, taus=(F(-1),) + DEPOT.taus[1:]))


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase8Pipeline(unittest.TestCase):
    """SPEC.md §11 exact targets, single-pass emission, byte identity across all six witness
    files."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P8_a.lean"
        cls.out = se.run_pipeline_phase8(BIO_CSV, cls.path)
        cls.text = cls.path.read_text(encoding="utf-8")

    def test_twelve_exact_targets(self):
        o = self.out
        self.assertEqual(o["nominal_obj"], F(150014473957, 444962700000))
        self.assertEqual(o["box_obj"], F(145175334333, 310184628250))
        self.assertEqual(o["box_por"], F(1474728563407594091, 11266986913029900000))
        self.assertEqual(o["slab_obj"], F(282834276453, 631313576500))
        self.assertEqual(o["slab_por"], F(62289058445027051779, 561821987092193100000))
        self.assertEqual(o["saving"], F(15681258557671753509, 783295068143321744500))
        self.assertEqual(o["box_failed_rows"], [2])
        self.assertGreater(sum(o["tight_ray"]), 0)
        self.assertEqual(o["tight_obj"], F(11344722786627, 24717026694370))
        self.assertEqual((o["b_don"], o["b_vita"], o["b_lys"]),
                         (F(202249, 2730), F(19621927366, 66744405), F(67897, 45500)))
        self.assertEqual((o["slab_don"], o["slab_vita"], o["slab_lys"]),
                         (F(60), F(500), F(436921381299, 157828394125)))
        self.assertEqual(o["b_failed_rows"], [2, 3, 5, 6, 8, 9])
        self.assertGreater(sum(o["shock_ray"]), 0)
        self.assertEqual(o["rescue_obj"], F(40012614868347, 75707063600000))
        self.assertEqual(o["shock_cost"], F(7695908883931935604491, 95589794175257930800000))
        self.assertEqual(o["mass_obj"], F(887728901127, 1783815116000))
        self.assertEqual(o["scale_obj"], F(11430027852967, 25252543060000))
        self.assertTrue(o["exact_domain"])
        self.assertEqual((o["scale_x"][4], o["scale_x"][6]), (0, 0))
        self.assertEqual(o["sheet_cost"], F(90761, 200000))
        self.assertEqual((o["worst_don"], o["worst_vita"], o["worst_kcal"]),
                         (F(5999, 100), F(25509, 50), F(10500703, 5000)))
        self.assertEqual(o["d1_verdict"], "invalid")
        self.assertEqual(o["d1_avg"], F(5027, 276))
        self.assertEqual(o["d2_failed_rows"], [[2, 3, 5, 7, 8], [8]])
        self.assertEqual(o["d2b_don"], F(76))

    def test_emitted_text(self):
        for needle in ("def checkDesignatedBioPoR (rob nom : PrimalDualCert) : Bool :=",
                       "checkBioSlabPoR Lbio baselineCaps stocks7 nomsBio rob nom",
                       "theorem bio_designated_por_certified", "theorem bio_depot_sound",
                       "`1/28` kg ≈ 35.714 g", "def checkFrozenBioDepotSheet",
                       "def evaluateFrozenBioDepotSheet", "theorem cost_of_shock",
                       "JECFA 2010 DON PMTDI 60 µg/day"):
            self.assertIn(needle, self.text)
        for bad in ("sorry", "native_decide", "ofReduceBool", "admit", "@@"):
            self.assertNotIn(bad, self.text)

    def test_regeneration_byte_identical_all_six(self):
        jobs = (("Witnesses.lean", lambda o: se.run_pipeline(GOOD_CSV, o)),
                ("Phase4Witnesses.lean", lambda o: se.run_pipeline_phase4(GOOD_CSV, o)),
                ("Phase5Witnesses.lean", lambda o: se.run_pipeline_phase5(P5_CSV, o, v1_csv=GOOD_CSV)),
                ("Phase6Witnesses.lean", lambda o: se.run_pipeline_phase6(DAIRY_CSV, o)),
                ("Phase7Witnesses.lean", lambda o: se.run_pipeline_phase7(CPG_CSV, o)),
                ("Phase8Witnesses.lean", lambda o: se.run_pipeline_phase8(BIO_CSV, o)))
        self.assertEqual(tuple(n for n, _ in jobs), WITNESS_FILES)
        for name, fn in jobs:
            a, b = Path(_TMP.name) / f"p8g1_{name}", Path(_TMP.name) / f"p8g2_{name}"
            fn(a)
            fn(b)
            self.assertEqual(a.read_bytes(), b.read_bytes(), name)
            self.assertEqual(a.read_bytes(), (REPO / "RobustFormulation" / name).read_bytes(), name)

    def test_single_pass_emission_and_provenance(self):
        for name in ("lot_@@nominal_float@@", "lot_@@foo@@"):
            csv_path = write_bio_variant(set_field(0, "commodity", name))
            out = Path(_TMP.name) / f"p8sp_{write_variant.count}.lean"
            se.run_pipeline_phase8(csv_path, out)
            text = out.read_text(encoding="utf-8")
            self.assertIn(f'⟨"{name}", .cerealWheat', text)
            self.assertIn("CUSTOM CSV, differs from FROZEN_BIO_STOCKS", text)
            self.assertNotIn("from data/biosecurity_ration_stocks.csv.", text.splitlines()[0])
        canon = Path(_TMP.name) / "p8sp_canon.lean"
        se.run_pipeline_phase8(BIO_CSV, canon)
        self.assertEqual(canon.read_bytes(),
                         (REPO / "RobustFormulation" / "Phase8Witnesses.lean").read_bytes())
        self.assertNotIn("CUSTOM CSV", canon.read_text(encoding="utf-8"))

    def test_template_tokens_match(self):
        import re
        self.assertTrue(re.findall(r"@@([a-z0-9_]+)@@", se.LEAN_TEMPLATE_P8))
        broken = se.LEAN_TEMPLATE_P8
        try:
            se.LEAN_TEMPLATE_P8 = broken + "\n-- @@unknown_token@@\n"
            with self.assertRaises(ValueError):
                se.run_pipeline_phase8(BIO_CSV, Path(_TMP.name) / "p8_broken.lean")
        finally:
            se.LEAN_TEMPLATE_P8 = broken


# ---------------------------------------------------------------------------
# Phase 8 Gate 3 remediation (Tracks A–D; Phase8-Claude-Remediation.md)
# ---------------------------------------------------------------------------

class Phase8Gate3(unittest.TestCase):
    """Materialize-once inputs (P8-04 / P8-G01), Sphere 2018 mirrors (P8-01), scenario wrappers
    (P8-05), fiber functionals (P8-02a) and combining-mark names (P8-11). No solver needed."""

    @classmethod
    def setUpClass(cls):
        cls.S = tuple(se.load_bio_stocks(BIO_CSV))
        cls.L = se.DEFAULT_BIO_LIMITS
        cls.C = tuple(se.BASELINE_CAPS)
        cls.B = tuple(se.BIO_DEPOT_SHEET)
        cls.unit = [F(1, 10)] * 7

    @staticmethod
    def forms(seq):
        """The same sequence as a list, a tuple, a single-use iterator and a generator."""
        return (lambda: list(seq), lambda: tuple(seq), lambda: iter(list(seq)),
                lambda: (v for v in list(seq)))

    def test_lp_builders_accept_any_iterable(self):
        L, C, S = self.L, self.C, self.S
        for box, mass in ((False, False), (True, False), (False, True)):
            ref = se.build_bio_lp(L, list(C), list(S), box=box, mass=mass)
            self.assertEqual(list(ref.b[11:]), [-c for c in C])
            for mk_c in self.forms(C):
                for mk_s in self.forms(S):
                    self.assertEqual(se.build_bio_lp(L, mk_c(), mk_s(), box=box, mass=mass), ref)
        ref = se.build_bio_scale_lp(L, list(C), list(S), DEPOT)
        for mk_c in self.forms(C):
            for mk_s in self.forms(S):
                self.assertEqual(se.build_bio_scale_lp(L, mk_c(), mk_s(), DEPOT), ref)

    def test_tiers_accept_any_iterable(self):
        L, C, S, B = self.L, self.C, self.S, self.B
        for mk_c in self.forms(C):
            for mk_s in self.forms(S):
                for mk_b in self.forms(B):
                    self.assertTrue(se.check_bio_depot_batch(L, mk_c(), mk_s(), DEPOT, mk_b()))
                    self.assertTrue(se.check_designated_bio_depot_batch(L, mk_c(), mk_s(), DEPOT,
                                                                        mk_b()))
                    self.assertEqual(se.bio_depot_failures(L, mk_c(), mk_s(), DEPOT, mk_b()), [])
                    self.assertTrue(se.bio_depot_inputs_valid(L, mk_c(), mk_s(), DEPOT, mk_b()))
        for mk_s in self.forms(S):
            for mk_b in self.forms(B):
                self.assertTrue(se.check_frozen_bio_depot_sheet(mk_s(), mk_b()))
        for mk_s in self.forms(S):
            self.assertTrue(se.bio_stocks_valid(L, iter(list(C)), mk_s()))
            self.assertTrue(se.bio_duplicates_consistent(mk_s()))
            self.assertTrue(se.bio_names_trimmed_distinct(mk_s()))
            self.assertTrue(se.bio_depot_valid(mk_s(), DEPOT))
            se.require_bio_stocks(L, iter(list(C)), mk_s())
        xs = [F(51, 1000), F(349, 1000), F(688, 5000), F(95, 2000), F(0), F(8, 5000), F(0)]
        ref = se.evaluate_bio(L, list(C), list(S), xs)
        self.assertEqual(ref, "verified")
        for mk_c in self.forms(C):
            for mk_s in self.forms(S):
                for mk_x in self.forms(xs):
                    self.assertEqual(se.evaluate_bio(L, mk_c(), mk_s(), mk_x()), ref)
                    self.assertEqual(se.bio_failed_rows(L, mk_c(), mk_s(), mk_x()), [])

    def test_no_zero_padding_or_length_bypass(self):
        L, C, S = self.L, list(self.C), list(self.S)
        with self.assertRaises(ValueError):
            se.bio_rows(L, C[:3], S)
        with self.assertRaises(ValueError):
            se.bio_rows(L, C + [F(1)], S)
        with self.assertRaises(ValueError):
            se.bio_failed_rows(L, C, S, self.unit + [1])
        with self.assertRaises(ValueError):
            se.bio_failed_rows(L, C, S, self.unit[:6])
        with self.assertRaises(ValueError):
            se.bio_failed_rows(L, C[:3], S, self.unit)
        with self.assertRaises(ValueError):
            se.build_bio_lp(L, C[:3], S)
        self.assertEqual(se.evaluate_bio(L, C, S, self.unit + [1]), "invalid")
        self.assertFalse(se.check_bio_depot_batch(L, C, S, DEPOT, list(self.B) + [0]))
        self.assertFalse(se.check_frozen_bio_depot_sheet(S, list(self.B)[:6]))

    def test_rejects_strings_and_non_iterables(self):
        L, C, S = self.L, list(self.C), list(self.S)
        for bad in ("0.35", b"0.35", 7, None):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.bio_rows(L, bad, S)
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.evaluate_bio(L, C, S, bad)
        with self.assertRaises(ValueError):
            se.bio_stocks_valid(L, C, "wheat")
        with self.assertRaises(ValueError):
            se.check_frozen_bio_depot_sheet(S, ["x"] * 7)

    def test_inputs_not_mutated(self):
        C, S, B = list(self.C), list(self.S), list(self.B)
        c0, s0, b0 = list(C), list(S), list(B)
        se.check_designated_bio_depot_batch(self.L, C, S, DEPOT, B)
        se.evaluate_bio(self.L, C, S, self.unit)
        self.assertEqual((C, S, B), (c0, s0, b0))

    def test_sphere_2018_profile(self):
        sph = se.SPHERE_2018_BIO_LIMITS
        self.assertEqual(sph.min_vit_a_ug, 550)
        self.assertEqual(replace(sph, min_vit_a_ug=F(500)), se.DEFAULT_BIO_LIMITS)
        self.assertEqual(se.DEFAULT_BIO_LIMITS.min_vit_a_ug, 500)
        sheet = se.SPHERE_2018_DEPOT_SHEET
        self.assertEqual(sheet, (F(51), F(349), F(1377, 10), F(237, 5), F(0), F(19, 10), F(0)))
        self.assertTrue(se.check_designated_sphere2018_depot_batch(sph, self.C, self.S, DEPOT, sheet))
        self.assertTrue(se.check_frozen_sphere2018_depot_sheet(iter(self.S), iter(sheet)))
        # The historical 500 µg sheet fails the 550 µg profile (worst vitamin A 510.18 µg).
        self.assertFalse(se.check_frozen_sphere2018_depot_sheet(self.S, self.B))
        self.assertTrue(se.check_frozen_bio_depot_sheet(self.S, self.B))
        self.assertEqual(se.bio_depot_failures(sph, self.C, self.S, DEPOT, self.B), [6])
        # Wrong profile is rejected in either direction.
        self.assertFalse(se.check_designated_sphere2018_depot_batch(self.L, self.C, self.S, DEPOT,
                                                                    sheet))
        self.assertFalse(se.check_designated_bio_depot_batch(sph, self.C, self.S, DEPOT, sheet))

    def test_fiber_functionals(self):
        self.assertEqual(se.bio_kcal_k_with(0), se.BIO_K["kcal"])
        for v in (F(1, 10), F(17, 100)):
            self.assertEqual(se.bio_prot_share_k_with(v, 0), se.bio_prot_share_k(v))
            self.assertEqual(se.bio_fat_share_k_with(v, 0), se.bio_fat_share_k(v))
        self.assertEqual(se.bio_prot_share_k_with(F(1, 10), 2000)[3], F(-200))
        self.assertEqual(se.bio_kcal_k_with(2000)[3], F(2000))

    def test_scenario_wrappers(self):
        S, C = list(self.S), list(self.C)
        xs = [F(51, 1000), F(349, 1000), F(688, 5000), F(95, 2000), F(0), F(8, 5000), F(0)]
        self.assertEqual(se.evaluate_frozen_bio_scenario(C, xs), "verified")
        self.assertTrue(se.check_designated_bio_scenario(self.L, C, iter(S), iter(xs)))
        self.assertEqual(se.evaluate_frozen_bio_scenario(se.SHOCK_CAPS, xs), "indeterminate")
        self.assertEqual(se.evaluate_frozen_bio_scenario(C, xs + [0]), "invalid")
        # P8-05: duplicate lentils and a wheat/lentil permutation pass generically only.
        dup = [S[2]] + S[1:]
        dup_x = [F(51, 1000), F(349, 1000), F(688, 5000), F(1, 20), F(0), F(8, 5000), F(0)]
        self.assertEqual(se.evaluate_bio(self.L, C, dup, dup_x), "verified")
        self.assertEqual(se.evaluate_designated_bio_scenario(self.L, C, dup, dup_x), "invalid")
        perm = [S[2], S[1], S[0]] + S[3:]
        perm_x = [F(19, 100), F(349, 1000), F(0), F(1, 20), F(0), F(8, 5000), F(0)]
        self.assertEqual(se.evaluate_bio(self.L, se.SHOCK_CAPS, perm, perm_x), "verified")
        self.assertEqual(se.evaluate_designated_bio_scenario(self.L, se.SHOCK_CAPS, perm, perm_x),
                         "invalid")

    def test_scale_deployable_side_conditions(self):
        pair = [self.S[0], replace(self.S[0], name="second")]
        device = se.BioDepotSpec(F(1000), (F(1, 1000), F(1, 1000)))
        self.assertFalse(se.check_bio_scale_deployable(self.L, [F(3, 5), F(1, 1000)], pair, device,
                                                       [F(52, 100), F(0)]))
        self.assertTrue(se.check_bio_scale_deployable(self.L, [F(3, 5), F(1, 1000)], pair, device,
                                                      [F(52, 100), F(1, 1000)]))

    def test_combining_mark_names(self):
        for bad in ("\ufe0f", "\u0301", "\u0301wheat", "\ufe0f\u0301"):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.validate_bio_csv(write_bio_variant(set_field(0, "commodity", bad)))
        for good in ("maïs", "avoine_é", "e\u0301_blé", "farine_é"):
            se.validate_bio_csv(write_bio_variant(set_field(0, "commodity", good)))


@unittest.skipUnless(HAVE_SCIPY, "scipy/numpy not available")
class Phase8Gate3Pipeline(unittest.TestCase):
    """Option C: the seven exact Sphere 2018 (550 µg) targets and their emitted witnesses."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P8_g3.lean"
        cls.out = se.run_pipeline_phase8(BIO_CSV, cls.path)
        cls.text = cls.path.read_text(encoding="utf-8")

    def test_seven_sphere_targets(self):
        o = self.out
        self.assertEqual(o["sphere_nominal_obj"], F(151816069207, 444962700000))
        self.assertEqual(o["sphere_box_obj"], F(293805435141, 620369256500))
        self.assertEqual(o["sphere_slab_obj"], F(71587451082, 157828394125))
        self.assertEqual(o["sphere_scale_obj"], F(11570648967967, 25252543060000))
        self.assertEqual(o["sphere_sheet_cost"], F(91833, 200000))
        self.assertEqual(o["sphere_rescue_obj"], F(40434620271747, 75707063600000))
        self.assertEqual(o["sphere_mass_obj"], F(888004455877, 1783815116000))
        self.assertEqual((o["sphere_worst_vita"], o["sphere_worst_don"], o["sphere_worst_kcal"]),
                         (F(13942, 25), F(11999, 200), F(1312528, 625)))
        self.assertEqual(o["hist_sheet_worst_vita"], F(25509, 50))
        taus = se.DEFAULT_BIO_DEPOT.taus
        self.assertTrue(all(x >= t for x, t in zip(o["sphere_scale_x"], taus)))

    def test_historical_targets_unchanged(self):
        o = self.out
        self.assertEqual(o["nominal_obj"], F(150014473957, 444962700000))
        self.assertEqual(o["slab_obj"], F(282834276453, 631313576500))
        self.assertEqual(o["sheet_cost"], F(90761, 200000))

    def test_emitted_gate3_text(self):
        for needle in ("def Lsphere : BioLimits := sphere2018BioLimits",
                       "## Sphere Handbook 2018 (550 µg Vitamin A) profile (Option C)",
                       "def sphereDepotSheet : List Rat := [(51), (349), (1377/10), (237/5), (0), (19/10), (0)]",
                       "theorem frozen_sphere_rejects_historical_sheet",
                       "evaluateFrozenSphere2018DepotSheet bioDepotSheet = .indeterminate",
                       "theorem scale_deployable", "def evaluateFrozenBaselineRation",
                       "def evaluateFrozenShockRation", "def evaluateFrozenRescueRation",
                       "`1/8982` kg oil", "`349 + 1 = 350` kg", "`703/5000` kcal/day",
                       "parent-DON-only", "JECFA 2010 DON PMTDI 60 µg/day",
                       "`1/28` kg ≈ 35.714 g"):
            self.assertIn(needle, self.text)
        for bad in ("sorry", "native_decide", "ofReduceBool", "admit", "@@"):
            self.assertNotIn(bad, self.text)



# ---------------------------------------------------------------------------
# Phase 8.1: Track E operational guardbands (SPEC.md §12)
# ---------------------------------------------------------------------------

WITNESS_FILES_P81 = WITNESS_FILES + ("Phase8_1Witnesses.lean",)
P81_NEW_MODULES = ("BioOperational.lean", "Phase8_1Witnesses.lean", "Phase8_1Regressions.lean")


class Phase8_1Tests(unittest.TestCase):
    """Import isolation, Day-1 Gate-3 guards and Lean-parity mirrors (no solver needed)."""

    @classmethod
    def setUpClass(cls):
        cls.S = tuple(se.load_bio_stocks(BIO_CSV))
        cls.L = se.SPHERE_2018_BIO_LIMITS
        cls.C = tuple(se.RESILIENT_CAPS)
        cls.B = tuple(se.OP_GUARD_DEPOT_SHEET)
        cls.op = se.DEFAULT_BIO_OP_SPEC

    forms = staticmethod(Phase8Gate3.forms)

    def test_bio_op_module_imports(self):
        text = (REPO / "RobustFormulation" / "BioOperational.lean").read_text(encoding="utf-8")
        imports = [l for l in text.splitlines() if l.startswith("import ")]
        self.assertEqual(imports, ["import RobustFormulation.SlabCore",
                                   "import RobustFormulation.Checker",
                                   "import RobustFormulation.BiosecurityRation"])
        for banned in ("FSISLimits", "IngredientBox", "DairyLimits", "DairyStream", "CpgLimits",
                       "CpgIngredient", "Witnesses", "Regressions"):
            self.assertNotIn(banned, text)
        for mod in ("BoxRobust", "RobustLP", "CoupledSimplex", "ResidualSlab", "OperationalMargins",
                    "DairyStandardization", "CpgLabeling"):
            self.assertNotIn(f"RobustFormulation.{mod}", text)
        for name in P81_NEW_MODULES:
            body = (REPO / "RobustFormulation" / name).read_text(encoding="utf-8")
            for bad in ("sorry", "native_decide", "ofReduceBool", "admit"):
                self.assertNotIn(bad, body, name)
        root = (REPO / "RobustFormulation.lean").read_text(encoding="utf-8")
        for name in P81_NEW_MODULES:
            self.assertIn(f"import RobustFormulation.{name[:-5]}", root)

    def test_slots_and_immutable(self):
        for obj in (se.DEFAULT_BIO_MARGINS, se.ZERO_BIO_MARGINS, se.DEFAULT_BIO_OP_SPEC):
            with self.assertRaises(TypeError):
                vars(obj)
            self.assertFalse(hasattr(obj, "__dict__"))
        with self.assertRaises(Exception):
            se.DEFAULT_BIO_OP_SPEC.delta_p = F(0)
        with self.assertRaises(Exception):
            se.DEFAULT_BIO_MARGINS.margin_kcal = F(0)
        op = replace(se.DEFAULT_BIO_OP_SPEC, delta_p=F(1, 10))
        self.assertEqual(op.delta_p, F(1, 10))
        self.assertEqual(se.DEFAULT_BIO_OP_SPEC.delta_p, F(1, 20))
        self.assertEqual(hash(se.DEFAULT_BIO_OP_SPEC), hash(replace(se.DEFAULT_BIO_OP_SPEC)))
        for const in (se.RESILIENT_CAPS, se.RESILIENT_DEPOT.taus, se.OP_GUARD_DEPOT_SHEET,
                      se.P81_SLACK_ROWS):
            self.assertIsInstance(const, tuple)

    def test_default_values_match_lean(self):
        m = se.DEFAULT_BIO_MARGINS
        self.assertEqual((m.margin_kcal, m.margin_prot_share, m.margin_fat_share,
                          m.margin_lysine_g, m.margin_vit_a_ug, m.margin_don_ug, m.margin_cap_kg),
                         (F(25), F(1, 200), F(1, 200), F(0), F(20), F(3), F(1, 200)))
        self.assertEqual((self.op.fib_max, self.op.delta_p), (F(2000), F(1, 20)))
        self.assertEqual(self.C, (F(7, 20), F(7, 20), F(3, 20), F(2, 25), F(1, 20), F(1, 100),
                                  F(3, 50)))
        self.assertEqual(se.RESILIENT_DEPOT.batch_persons, F(1000))
        self.assertEqual(sum(self.B, F(0)), F(6007, 10))
        lean = (REPO / "RobustFormulation" / "BioOperational.lean").read_text(encoding="utf-8")
        for needle in ("def resilientCaps : List Rat := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 3/50]",
                       "def defaultBioOpSpec : BioOpSpec := ⟨2000, 1/20, defaultBioMargins⟩"):
            self.assertIn(needle, lean)

    def test_tightened_limits_formulas(self):
        tl = se.tighten_bio_op_limits(self.L, self.op)
        d = F(1, 20)
        self.assertEqual(tl.min_kcal, (self.L.min_kcal + 25) / (1 - d))
        self.assertEqual(tl.max_don_ug, (self.L.max_don_ug - 3) / (1 + d))
        self.assertEqual(tl.max_vit_a_ug, self.L.max_vit_a_ug / (1 + d))
        self.assertEqual(tl.min_vit_a_ug, (self.L.min_vit_a_ug + 20) / (1 - d))
        self.assertEqual(tl.min_prot_share, self.L.min_prot_share + F(1, 200))
        self.assertEqual(tl.max_ration_kg, self.L.max_ration_kg)
        self.assertEqual(tl.min_ration_kg, self.L.min_ration_kg)
        zero = se.unbuffered_op_spec(0, 0)
        self.assertEqual(se.tighten_bio_op_limits(self.L, zero), self.L)
        self.assertEqual(se.tighten_bio_caps(self.C, 0), self.C)

    def test_cap_buffer_never_clamps(self):
        thin = self.C[:6] + (F(1, 400),)
        tight = se.tighten_bio_caps(thin, F(1, 200))
        self.assertEqual(tight[6], F(-1, 400))
        self.assertEqual(se.tighten_bio_caps((F(0),) * 7, F(1, 200)), (F(0),) * 7)
        self.assertFalse(se.bio_op_valid(self.L, thin, self.op))
        self.assertTrue(se.bio_op_valid(self.L, self.C, self.op))
        self.assertEqual(se.evaluate_bio_op(self.L, thin, self.op, self.S, [F(1, 10)] * 7),
                         "invalid")
        with self.assertRaises(ValueError):
            se.build_bio_op_lp(self.L, thin, self.op, self.S)
        self.assertFalse(se.check_bio_op_depot_batch(self.L, thin, self.op, self.S,
                                                     se.RESILIENT_DEPOT, self.B))

    def test_invalid_specs_rejected(self):
        bad = [replace(self.op, delta_p=F(1)), replace(self.op, delta_p=F(-1)),
               replace(self.op, fib_max=F(-1)), replace(self.op, delta_p=F(3, 2))]
        for f in se.BioMargins.__slots__:
            bad.append(replace(self.op, margins=replace(se.DEFAULT_BIO_MARGINS, **{f: F(-1)})))
        for op in bad:
            self.assertFalse(se.bio_op_spec_valid(op), op)
            self.assertFalse(se.bio_op_valid(self.L, self.C, op), op)
            with self.assertRaises(ValueError):
                se.tighten_bio_op_limits(self.L, op)
            self.assertEqual(se.evaluate_bio_op(self.L, self.C, op, self.S, [F(1, 10)] * 7),
                             "invalid")
        for junk in (None, "spec", (F(2000), F(1, 20)), 7):
            self.assertFalse(se.bio_op_spec_valid(junk))
        self.assertFalse(se.bio_margins_valid("margins"))
        don = replace(self.op, margins=replace(se.DEFAULT_BIO_MARGINS, margin_don_ug=F(61)))
        self.assertTrue(se.bio_op_spec_valid(don))
        self.assertFalse(se.bio_op_valid(self.L, self.C, don))

    def test_no_zero_padding_or_length_bypass(self):
        L, C, S, op = self.L, list(self.C), list(self.S), self.op
        with self.assertRaises(ValueError):
            se.bio_op_rows(L, C[:3], op, S)
        with self.assertRaises(ValueError):
            se.bio_op_rows(L, C + [F(1)], op, S)
        with self.assertRaises(ValueError):
            se.bio_op_failed_rows(L, C, op, S, [F(1, 10)] * 8)
        with self.assertRaises(ValueError):
            se.bio_op_failed_rows(L, C, op, S, [F(1, 10)] * 6)
        self.assertEqual(se.evaluate_bio_op(L, C, op, S, [F(1, 10)] * 8), "invalid")
        self.assertEqual(se.evaluate_bio_op(L, C, op, S, [F(1, 10)] * 6), "invalid")
        self.assertFalse(se.check_bio_op_depot_batch(L, C, op, S, se.RESILIENT_DEPOT,
                                                     list(self.B) + [0]))
        self.assertFalse(se.check_frozen_op_depot_sheet(S, list(self.B)[:6]))
        with self.assertRaises(ValueError):
            se.bio_op_depot_slacks(L, C, op, S, se.RESILIENT_DEPOT, list(self.B)[:6])

    def test_rejects_strings_and_non_iterables(self):
        L, C, S, op = self.L, list(self.C), list(self.S), self.op
        for bad in ("0.35", b"0.35", 7, None):
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.bio_op_rows(L, bad, op, S)
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.evaluate_bio_op(L, C, op, S, bad)
            with self.assertRaises(ValueError, msg=repr(bad)):
                se.tighten_bio_caps(bad, 0)
        with self.assertRaises(ValueError):
            se.check_frozen_op_depot_sheet(S, ["x"] * 7)

    def test_any_iterable_materialized_once(self):
        L, C, S, B, op = self.L, self.C, self.S, self.B, self.op
        ref_lp = se.build_bio_op_lp(L, list(C), op, list(S))
        ref_rows = se.bio_op_rows(L, list(C), op, list(S))
        for mk_c in self.forms(C):
            for mk_s in self.forms(S):
                self.assertEqual(se.build_bio_op_lp(L, mk_c(), op, mk_s()), ref_lp)
                self.assertEqual(se.bio_op_rows(L, mk_c(), op, mk_s()), ref_rows)
                self.assertEqual(se.build_bio_op_scale_lp(L, mk_c(), op, mk_s(), se.RESILIENT_DEPOT),
                                 se.build_bio_op_scale_lp(L, C, op, S, se.RESILIENT_DEPOT))
                for mk_b in self.forms(B):
                    self.assertTrue(se.check_bio_op_depot_batch(L, mk_c(), op, mk_s(),
                                                                se.RESILIENT_DEPOT, mk_b()))
                    self.assertTrue(se.check_designated_op_depot_batch(L, mk_c(), op, mk_s(),
                                                                       se.RESILIENT_DEPOT, mk_b()))
                    self.assertEqual(se.bio_op_depot_failures(L, mk_c(), op, mk_s(),
                                                              se.RESILIENT_DEPOT, mk_b()), [])
        for mk_s in self.forms(S):
            for mk_b in self.forms(B):
                self.assertTrue(se.check_frozen_op_depot_sheet(mk_s(), mk_b()))
        xs = [b / 1000 for b in B]
        ref = se.evaluate_bio_op(L, list(C), op, list(S), xs)
        for mk_x in self.forms(xs):
            self.assertEqual(se.evaluate_bio_op(L, C, op, iter(list(S)), mk_x()), ref)

    def test_inputs_not_mutated(self):
        C, S, B = list(self.C), list(self.S), list(self.B)
        c0, s0, b0 = list(C), list(S), list(B)
        se.check_designated_op_depot_batch(self.L, C, self.op, S, se.RESILIENT_DEPOT, B)
        se.bio_op_depot_slacks(self.L, C, self.op, S, se.RESILIENT_DEPOT, B)
        self.assertEqual((C, S, B), (c0, s0, b0))

    def test_tier_mirrors(self):
        L, C, S, B, op = self.L, self.C, self.S, self.B, self.op
        unbuf = se.unbuffered_op_spec(2000, F(1, 20))
        self.assertTrue(se.check_bio_op_depot_batch(L, C, unbuf, S, se.RESILIENT_DEPOT, B))
        self.assertFalse(se.check_designated_op_depot_batch(L, C, unbuf, S, se.RESILIENT_DEPOT, B))
        self.assertFalse(se.check_designated_op_depot_batch(se.DEFAULT_BIO_LIMITS, C, op, S,
                                                            se.RESILIENT_DEPOT, B))
        self.assertFalse(se.check_designated_op_depot_batch(L, se.BASELINE_CAPS, op, S,
                                                            se.RESILIENT_DEPOT, B))
        self.assertFalse(se.check_designated_op_depot_batch(L, C, op, S, se.DEFAULT_BIO_DEPOT, B))
        off_grid = list(B)
        off_grid[0] += F(1, 100)
        self.assertFalse(se.check_designated_op_depot_batch(L, C, op, S, se.RESILIENT_DEPOT,
                                                            off_grid))
        self.assertFalse(se.check_frozen_op_depot_sheet(S[::-1], B))
        # The Phase 8 Sphere sheet fails rows [2, 3, 6, 8] under ±5% with baseline caps.
        self.assertEqual(se.bio_op_depot_failures(L, se.BASELINE_CAPS, unbuf, S,
                                                  se.DEFAULT_BIO_DEPOT,
                                                  se.SPHERE_2018_DEPOT_SHEET),
                         [2, 3, 6, 8])


class Phase8_1Pipeline(unittest.TestCase):
    """SPEC.md §12.3 exact targets, single-pass emission and byte identity across all seven
    witness files."""

    @classmethod
    def setUpClass(cls):
        cls.path = Path(_TMP.name) / "P81_a.lean"
        cls.out = se.run_pipeline_phase8_1(BIO_CSV, cls.path)
        cls.text = cls.path.read_text(encoding="utf-8")

    def test_nine_exact_targets(self):
        o = self.out
        self.assertEqual(o["fib_obj"], F(70956914784, 153820375375))
        self.assertEqual(o["fib_por"], F(1499258518804010706, 194217782633127557375))
        self.assertEqual(o["cliff2_rows"], [2, 3, 4, 6, 8, 12, 13, 17])
        self.assertEqual(o["res2_obj"], F(4738604749783, 9988966728125))
        self.assertEqual(o["res5_obj"], F(156609901651393, 312595899962500))
        self.assertEqual(o["res5_scale_obj"], F(31833709962186283, 62519179992500000))
        self.assertTrue(o["res5_deployable"])
        # Gate 3 `P81-01`: the scale LPs use RESILIENT_DEPOT (slot 6 is 1/5000, not 0).
        self.assertTrue(all(x >= t for x, t in zip(o["res5_scale_x"], se.RESILIENT_DEPOT.taus)))
        self.assertTrue(all(x >= t for x, t in zip(o["guard_x"], se.RESILIENT_DEPOT.taus)))
        self.assertEqual(o["rescue5_obj"], F(5870674289371301, 10003068798800000))
        self.assertEqual(o["cliff10_rows"], [2, 3, 6, 8, 10, 12, 13, 17])
        self.assertEqual(o["guard_obj"], F(1382970729661884051, 2498262283685000000))
        self.assertTrue(o["guard_deployable"])
        self.assertEqual(o["sheet_cost"], F(277229, 500000))
        self.assertEqual(o["sheet_total"], F(6007, 10))
        self.assertEqual(o["slacks"], {2: F(5049551, 190000), 3: F(316531, 25000),
                                       4: F(241274933, 1000000), 5: F(359001, 237500),
                                       6: F(260553, 9500), 8: F(5003, 1750),
                                       12: F(51, 10000), 13: F(51, 10000)})
        self.assertEqual(o["sph_sheet_failed_rows"], [2, 3, 6, 8])
        self.assertTrue(all(v >= 0 for v in o["cliff2_ray"]))
        self.assertTrue(all(v >= 0 for v in o["cliff10_ray"]))

    def test_emitted_text(self):
        for needle in ("namespace RobustFormulation.Phase8_1Witnesses",
                       "def fibOp : BioOpSpec := unbufferedOpSpec 2000 0",
                       "def op5 : BioOpSpec := unbufferedOpSpec 2000 (1/20)",
                       "theorem zeroOp_lp_eq_phase8", "theorem baseline_cliff_ray_checks",
                       "theorem rescue_cliff_ray_checks", "theorem op_scale_deployable",
                       "theorem op_guard_depot_sound", "def checkFrozenOpDepotSheet",
                       "def evaluateFrozenOpDepotSheet", "theorem frozen_op_depot_verified",
                       "from data/biosecurity_ration_stocks.csv."):
            self.assertIn(needle, self.text)
        for bad in ("sorry", "native_decide", "ofReduceBool", "admit", "@@"):
            self.assertNotIn(bad, self.text)

    def test_regeneration_byte_identical_all_seven(self):
        jobs = (("Witnesses.lean", lambda o: se.run_pipeline(GOOD_CSV, o)),
                ("Phase4Witnesses.lean", lambda o: se.run_pipeline_phase4(GOOD_CSV, o)),
                ("Phase5Witnesses.lean", lambda o: se.run_pipeline_phase5(P5_CSV, o, v1_csv=GOOD_CSV)),
                ("Phase6Witnesses.lean", lambda o: se.run_pipeline_phase6(DAIRY_CSV, o)),
                ("Phase7Witnesses.lean", lambda o: se.run_pipeline_phase7(CPG_CSV, o)),
                ("Phase8Witnesses.lean", lambda o: se.run_pipeline_phase8(BIO_CSV, o)),
                ("Phase8_1Witnesses.lean", lambda o: se.run_pipeline_phase8_1(BIO_CSV, o)))
        self.assertEqual(tuple(n for n, _ in jobs), WITNESS_FILES_P81)
        for name, fn in jobs:
            a, b = Path(_TMP.name) / f"p81g1_{name}", Path(_TMP.name) / f"p81g2_{name}"
            fn(a)
            fn(b)
            self.assertEqual(a.read_bytes(), b.read_bytes(), name)
            self.assertEqual(a.read_bytes(), (REPO / "RobustFormulation" / name).read_bytes(), name)

    def test_single_pass_emission_and_provenance(self):
        for name in ("lot_@@sph0@@", "lot_@@foo@@"):
            csv_path = write_bio_variant(set_field(0, "commodity", name))
            out = Path(_TMP.name) / f"p81sp_{write_variant.count}.lean"
            se.run_pipeline_phase8_1(csv_path, out)
            text = out.read_text(encoding="utf-8")
            self.assertIn(f'⟨"{name}", .cerealWheat', text)
            self.assertIn("CUSTOM CSV, differs from FROZEN_BIO_STOCKS", text)
            self.assertNotIn("from data/biosecurity_ration_stocks.csv.", text.splitlines()[0])
        self.assertNotIn("CUSTOM CSV", self.text)

    def test_template_tokens_match(self):
        import re
        self.assertTrue(re.findall(r"@@([a-z0-9_]+)@@", se.LEAN_TEMPLATE_P8_1))
        broken = se.LEAN_TEMPLATE_P8_1
        try:
            se.LEAN_TEMPLATE_P8_1 = broken + "\n-- @@unknown_token@@\n"
            with self.assertRaises(ValueError):
                se.run_pipeline_phase8_1(BIO_CSV, Path(_TMP.name) / "p81_broken.lean")
        finally:
            se.LEAN_TEMPLATE_P8_1 = broken


class Phase8_1Gate3(unittest.TestCase):
    """Gate 3 remediation (audits/phase-8-1/Phase8_1-Claude-Remediation.md): the pipeline fails
    closed on an undeployable scale optimum, and every Phase 8.1 entry point takes exact
    rationals only (`P81-01`, `P81-02`, `P81-G01`, `P81-03a–d`, `P81-04`, `P81-06`, `P81-08`)."""

    @classmethod
    def setUpClass(cls):
        cls.S, cls.L = se.FROZEN_BIO_STOCKS, se.SPHERE_2018_BIO_LIMITS
        cls.C, cls.O = se.RESILIENT_CAPS, se.DEFAULT_BIO_OP_SPEC
        cls.D, cls.M = se.RESILIENT_DEPOT, se.OP_GUARD_DEPOT_SHEET
        cls.X = tuple(m / 1000 for m in cls.M)

    def kcal(self, k):
        return replace(self.O, margins=replace(self.O.margins, margin_kcal=k))

    def test_p81_01_undeployable_scale_never_emitted(self):
        donated = write_bio_text(lambda t: t.replace(",4.80,", ",0,"))
        out = Path(_TMP.name) / "p81g3_sentinel.lean"
        out.write_text("SENTINEL", encoding="utf-8")
        with self.assertRaises(ValueError) as cm:
            se.run_pipeline_phase8_1(donated, out)
        self.assertIn("res5_scale (failing bins [2]", str(cm.exception))
        self.assertEqual(out.read_text(encoding="utf-8"), "SENTINEL")
        missing = Path(_TMP.name) / "p81g3_never_created.lean"
        with self.assertRaises(ValueError):
            se.run_pipeline_phase8_1(donated, missing)
        self.assertFalse(missing.exists())

    def test_p81_01_in_memory_source_and_sink(self):
        from io import StringIO
        raw = BIO_CSV.read_text(encoding="utf-8")

        class Source:
            name = "custom.csv"

            def __init__(self, text):
                self.text = text

            def exists(self):
                return True

            def open(self, *a, **kw):
                return StringIO(self.text)

        class Sink:
            opened = False

            def open(self, *a, **kw):
                Sink.opened = True
                return self

            def __enter__(self):
                return self

            def __exit__(self, *a):
                return False

            def write(self, t):
                self.text = t
        with self.assertRaises(ValueError):
            se.run_pipeline_phase8_1(Source(raw.replace(",4.80,", ",0,")), Sink())
        self.assertFalse(Sink.opened)
        notes = Sink()
        se.run_pipeline_phase8_1(Source(raw.replace("Synthetic enriched", "Other enriched")), notes)
        self.assertIn("custom.csv (matches FROZEN_BIO_STOCKS data contract; source differs from "
                      "data/biosecurity_ration_stocks.csv)", notes.text.splitlines()[0])

    def test_p81_02_float_limits_rejected(self):
        L, C, O, S, D, M = self.L, self.C, self.O, self.S, self.D, self.M
        bad = replace(L, min_kcal=2100.0)
        edge = self.kcal(F("25.247755") + F(1, 10 ** 16))
        self.assertFalse(se.check_bio_op_depot_batch(bad, C, edge, S, D, M))
        self.assertFalse(se.check_bio_op_depot_batch(L, C, edge, S, D, M))
        self.assertFalse(se.bio_op_valid(bad, C, O))
        self.assertFalse(se.bio_op_depot_inputs_valid(bad, C, O, S, D, M))
        self.assertEqual(se.evaluate_bio_op(bad, C, O, S, self.X), "invalid")
        for call in (lambda: se.build_bio_op_lp(bad, C, O, S),
                     lambda: se.build_bio_op_scale_lp(bad, C, O, S, D),
                     lambda: se.bio_op_rows(bad, C, O, S),
                     lambda: se.bio_op_depot_slacks(bad, C, O, S, D, M),
                     lambda: se.tighten_bio_op_limits(bad, O),
                     lambda: se.bio_op_failed_rows(bad, C, O, S, self.X)):
            with self.assertRaises(ValueError):
                call()

    def test_p81_02_exact_boundary(self):
        L, C, S, D, M = self.L, self.C, self.S, self.D, self.M
        at = self.kcal(F("25.247755"))
        self.assertEqual(se.bio_op_depot_slacks(L, C, at, S, D, M)[2], 0)
        self.assertTrue(se.check_bio_op_depot_batch(L, C, at, S, D, M))
        self.assertTrue(se.check_bio_op_depot_batch(L, C, self.kcal(F("25.247755") - F(1, 10 ** 16)),
                                                    S, D, M))
        over = self.kcal(F("25.247755") + F(1, 10 ** 16))
        self.assertEqual(se.bio_op_depot_slacks(L, C, over, S, D, M)[2], F(-1, 9500000000000000))
        self.assertEqual(se.bio_op_depot_failures(L, C, over, S, D, M), [2])
        self.assertTrue(se.check_bio_op_depot_batch(L, C, self.kcal(decimal.Decimal("25.247755")),
                                                    S, D, M))

    def test_p81_g01_exact_inputs_everywhere(self):
        L, C, O, S, D, M = self.L, self.C, self.O, self.S, self.D, self.M
        for args in ((2000, 0.05), (2000.0, F(1, 20)), (True, 0), (2000, None), (2000, "0.05"),
                     (decimal.Decimal("Infinity"), 0), (2000, decimal.Decimal("NaN"))):
            with self.assertRaises(ValueError, msg=repr(args)):
                se.unbuffered_op_spec(*args)
        self.assertEqual(se.unbuffered_op_spec(2000, decimal.Decimal("0.05")).delta_p, F(1, 20))
        check = se.check_bio_op_depot_batch
        self.assertTrue(check(L, C, O, S, D, M))
        self.assertFalse(check(L, C, O, S, replace(D, batch_persons=1000.0), M))
        self.assertFalse(check(L, C, O, S, replace(D, batch_persons=True), M))
        self.assertFalse(check(L, C, O, S, replace(D, taus=(0.001,) + D.taus[1:]), M))
        self.assertFalse(check(L, C, O, S, replace(D, taus=list(D.taus[:4]) + [False] + list(D.taus[5:])), M))
        self.assertFalse(check(L, C, O, S, "depot", M))
        self.assertFalse(check(L, C, replace(O, fib_max=2000.0), S, D, M))
        self.assertFalse(check(L, C, O, (replace(S[0], cost=True),) + S[1:], D, M))
        lo, hi = S[0].comp[0]
        self.assertFalse(check(L, C, O, (replace(S[0], comp=((float(lo), hi),) + S[0].comp[1:]),)
                               + S[1:], D, M))
        self.assertTrue(check(L, C, replace(O, fib_max=decimal.Decimal("2000")), S, D, M))
        for f in (se._op_rat,):
            for bad in (0.5, True, False, None, "1", decimal.Decimal("Infinity"),
                        decimal.Decimal("-Infinity"), decimal.Decimal("NaN"), float("nan")):
                with self.assertRaises(ValueError, msg=repr(bad)):
                    f(bad)
        self.assertEqual(se._op_rat(decimal.Decimal("0.05")), F(1, 20))
        self.assertEqual(se._op_rat(7), F(7))
        lp = se.build_bio_op_scale_lp(L, C, O, S, D)
        self.assertTrue(all(type(v) is F for row in lp.A for v in row))
        self.assertTrue(all(type(v) is F for v in lp.b) and all(type(v) is F for v in lp.c))

    def test_p81_03a_scale_deployable_validates_inputs(self):
        L, C, O, S, D, X = self.L, self.C, self.O, self.S, self.D, self.X
        self.assertTrue(se.check_bio_op_scale_deployable(L, C, O, S, D, X))
        for cf in ((), C[:-1], C + (F(1),)):
            self.assertFalse(se.check_bio_op_scale_deployable(L, cf, O, S, D, X))
        self.assertFalse(se.check_bio_op_scale_deployable(L, C, O, [None] * 7, D, X))
        self.assertFalse(se.check_bio_op_scale_deployable(replace(L, min_kcal=2100.0), C, O, S, D, X))
        self.assertFalse(se.check_bio_op_scale_deployable(L, C, O, S, D, X[:6]))
        self.assertFalse(se.check_bio_op_scale_deployable(L, C, O, S[:6] + (replace(S[6], cost=F(-1)),),
                                                          D, X))
        self.assertFalse(se.check_bio_op_scale_deployable(L, C, replace(O, delta_p=F(1)), S, D, X))
        self.assertFalse(se.check_bio_op_scale_deployable(L, C, O, S, replace(D, taus=D.taus[:6]), X))
        self.assertFalse(se.check_bio_op_scale_deployable(L, C, O, S, D, (0,) * 7))

    def test_p81_03b_negative_amounts(self):
        L, C, O, S, X = self.L, self.C, self.O, self.S, self.X
        x = (*X[:4], -F(1, 10 ** 6), *X[5:])
        with self.assertRaises(ValueError):
            se.bio_op_failed_rows(L, C, O, S, x)
        self.assertEqual(se.evaluate_bio_op(L, C, O, S, x), "invalid")
        self.assertEqual(se.bio_op_failed_rows(L, C, O, S, X), [])

    def test_p81_03c_validators_return_bool(self):
        O, L, C = self.O, self.L, self.C
        for v in (float("inf"), float("-inf"), float("nan"), decimal.Decimal("Infinity"),
                  decimal.Decimal("-Infinity"), decimal.Decimal("NaN"), True, 2000.0, None, "1"):
            self.assertIs(se.bio_op_spec_valid(replace(O, fib_max=v)), False, repr(v))
            self.assertIs(se.bio_op_spec_valid(replace(O, delta_p=v)), False, repr(v))
            self.assertIs(se.bio_margins_valid(replace(O.margins, margin_kcal=v)), False, repr(v))
            self.assertIs(se.bio_op_spec_valid(replace(O, margins=replace(O.margins, margin_don_ug=v))),
                          False, repr(v))
            self.assertIs(se.bio_op_valid(L, C, replace(O, fib_max=v)), False, repr(v))
        self.assertIs(se.bio_op_spec_valid(replace(O, fib_max=decimal.Decimal("2000"))), True)
        self.assertIs(se.bio_margins_valid(O.margins), True)

    def test_p81_03d_bool_never_coerced(self):
        L, C, O, S, D, M, X = self.L, self.C, self.O, self.S, self.D, self.M, self.X
        bad_m = (*M[:4], False, *M[5:])
        bad_c = (*C[:6], True)
        with self.assertRaises(ValueError):
            se._op_fracs([F(1), False], "x")
        for call in (lambda: se.check_frozen_op_depot_sheet(S, bad_m),
                     lambda: se.check_frozen_op_depot_sheet(iter(S), iter(bad_m)),
                     lambda: se.check_bio_op_depot_batch(L, C, O, S, D, bad_m),
                     lambda: se.check_designated_op_depot_batch(L, C, O, S, D, bad_m),
                     lambda: se.check_bio_op_depot_batch(L, bad_c, O, S, D, M),
                     lambda: se.bio_op_valid(L, bad_c, O),
                     lambda: se.tighten_bio_caps(bad_c, 0),
                     lambda: se.evaluate_bio_op(L, C, O, S, (*X[:6], True)),
                     lambda: se.check_bio_op_scale_deployable(L, C, O, S, D, (*X[:6], True))):
            with self.assertRaises(ValueError):
                call()

    def test_p81_04_notes_only_provenance(self):
        notes = write_bio_text(lambda t: t.replace("Synthetic enriched", "Other enriched"))
        self.assertEqual(tuple(se.load_bio_stocks(notes)), se.FROZEN_BIO_STOCKS)
        out = Path(_TMP.name) / "p81g3_notes.lean"
        se.run_pipeline_phase8_1(notes, out)
        first = out.read_text(encoding="utf-8").splitlines()[0]
        self.assertIn("(matches FROZEN_BIO_STOCKS data contract; source differs from "
                      "data/biosecurity_ration_stocks.csv)", first)
        self.assertNotIn("CUSTOM CSV", first)
        canon = (REPO / "RobustFormulation" / "Phase8_1Witnesses.lean").read_text(encoding="utf-8")
        self.assertTrue(canon.splitlines()[0].endswith("from data/biosecurity_ration_stocks.csv."))

    def test_p81_06_terminology_and_docs(self):
        for name in P81_NEW_MODULES:
            body = (REPO / "RobustFormulation" / name).read_text(encoding="utf-8")
            self.assertNotIn("statutory", body, name)
        self.assertNotIn("statutory", se.LEAN_TEMPLATE_P8_1)
        w = (REPO / "RobustFormulation" / "Phase8_1Witnesses.lean").read_text(encoding="utf-8")
        for needle in ("FAO\n-- Food and Nutrition Paper 77 Ch. 3", "70% fermentability",
                       "FNP 77 Ch. 2", "unbuffered Sphere 2018 planning", "`±679/13571`",
                       "`609883/607602 τ`", "`±1371029/22371029`", "`7288245/2238694 τ`",
                       "homogeneous batch mixing", "this module's `stocks7`"):
            self.assertIn(needle, w)
        b = (REPO / "RobustFormulation" / "BioOperational.lean").read_text(encoding="utf-8")
        for needle in ("Raw predicate", "unbuffered project profile", "ASCII whitespace only"):
            self.assertIn(needle, b)

    def test_p81_08_short_ray_both_cliffs(self):
        L, S = self.L, self.S
        y6 = [0, 0, 17465, 173600, 0, 0, 0, 0, 221474, 0, 0, 0, 14098310, 129153660, 0, 0, 0,
              394770425]
        for caps, d in ((se.BASELINE_CAPS, F(1, 50)), (se.RESCUE_CAPS, F(1, 10))):
            lp = se.build_bio_op_lp(L, caps, se.unbuffered_op_spec(2000, d), S)
            self.assertGreater(sum(y * b for y, b in zip(y6, lp.b)), 0)
            self.assertTrue(all(sum(y * a for y, a in zip(y6, col)) <= 0 for col in zip(*lp.A)))
        r = (REPO / "RobustFormulation" / "Phase8_1Regressions.lean").read_text(encoding="utf-8")
        audit = (REPO / "RobustFormulation" / "AxiomAudit.lean").read_text(encoding="utf-8")
        self.assertIn("namespace Phase8_1Gate3", r)
        names = ("donated_optimal_not_deployable", "kcal_margin_exact_boundary",
                 "scale_deployable_rejects_empty_caps", "negative_amount_invalid",
                 "guarded_portion_boundary", "unbuffered_portion_boundary",
                 "guarded_tolerance_boundary", "unbuffered_tolerance_boundary", "short_ray_rows",
                 "short_ray_both_cliffs", "short_ray_length_guard")
        for t in names:
            self.assertIn(f"theorem {t}", r)
            self.assertIn(f"#print axioms RobustFormulation.Phase8_1Regressions.Phase8_1Gate3.{t}",
                          audit)


DATA = REPO / "data"


def _edited_csv(td, name, old, new):
    raw = (DATA / name).read_text(encoding="utf-8")
    assert raw.count(old) == 1, (name, old)
    p = Path(td) / "custom.csv"
    p.write_bytes(raw.replace(old, new).encode("utf-8"))
    return p


def lean_check_many(texts):
    """Compile generated Lean modules (plus appended checks) under `lake env lean`, in parallel."""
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
            procs.append(subprocess.Popen([lake, "env", "lean", str(f)], cwd=str(REPO),
                                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT))
        out = []
        for p in procs:
            data, _ = p.communicate(timeout=1800)
            out.append((p.returncode, data.decode("utf-8", "replace")))
        return out


class WR05Provenance(unittest.TestCase):
    """WR-05 + WR-G01: single-pass templates and honest provenance across Phases 1-6."""

    def test_fill_template_single_pass(self):
        self.assertEqual(se._fill_template("a @@x@@ b", {"x": "@@x@@"}), "a @@x@@ b")
        with self.assertRaises(ValueError):
            se._fill_template("@@x@@", {"x": 1, "y": 2})
        with self.assertRaises(ValueError):
            se._fill_template("@@x@@ @@y@@", {"x": 1})

    @unittest.skipUnless(HAVE_SCIPY, "needs scipy")
    def test_custom_banners_phases_1_to_5(self):
        with tempfile.TemporaryDirectory() as td:
            raw = GOOD_CSV.read_text(encoding="utf-8")
            p = Path(td) / "custom.csv"
            p.write_bytes((raw + "\n").encode("utf-8"))
            for render in (se.render_phase1, se.render_phase4):
                first = render(p)[0].splitlines()[0]
                self.assertIn("custom.csv (CUSTOM CSV, differs from data/sausage_ingredients.csv)",
                              first)
            p5 = Path(td) / "p5.csv"
            p5.write_bytes((P5_CSV.read_text(encoding="utf-8") + "\n").encode("utf-8"))
            first = se.render_phase5(p5, v1_csv=GOOD_CSV)[0].splitlines()[0]
            self.assertIn("p5.csv (CUSTOM CSV, differs from data/sausage_ingredients_p5.csv)", first)
            first = se.render_phase5(P5_CSV, v1_csv=p)[0].splitlines()[0]
            self.assertIn("from data/sausage_ingredients_p5.csv; v1 COA source custom.csv (CUSTOM "
                          "CSV, differs from data/sausage_ingredients.csv)", first)
        self.assertEqual(se.render_phase1(GOOD_CSV)[0].splitlines()[0],
                         "-- GENERATED by python/solve_and_emit.py from data/sausage_ingredients.csv."
                         " Do not edit by hand.")

    @unittest.skipUnless(HAVE_SCIPY, "needs scipy")
    def test_phase6_injection_and_banner(self):
        with tempfile.TemporaryDirectory() as td:
            p = _edited_csv(td, "dairy_streams.csv", "raw_milk,raw_milk",
                            "sample_@@silo_float@@,raw_milk")
            text = se.render_phase6(p)[0]
            self.assertIn('"sample_@@silo_float@@"', text)
            self.assertIn("custom.csv (CUSTOM CSV, differs from data/dairy_streams.csv)",
                          text.splitlines()[0])
            q = _edited_csv(td, "dairy_streams.csv", "Whole raw milk", "Whole raw milk!")
            self.assertIn("matches FROZEN_DAIRY_STREAMS data contract", se.render_phase6(q)[0])
        self.assertIn("from data/dairy_streams.csv.", se.render_phase6(DATA / "dairy_streams.csv")[0])

    def test_comment_text_has_no_line_breaks(self):
        self.assertEqual(se._lean_comment_text("a\nb\rc"), "a?b?c")


class WR04AtomicCli(unittest.TestCase):
    """WR-04: --validate-csv covers every active CSV; outputs are written only after every
    requested module rendered."""

    FLAGS = ("--emit", "--emit-phase4", "--emit-phase5", "--emit-phase6", "--emit-phase7",
             "--emit-phase8", "--emit-phase8-1")
    RENDERS = ("render_phase1", "render_phase4", "render_phase5", "render_phase6",
               "render_phase7", "render_phase8", "render_phase8_1")

    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.dir = Path(self.td.name)
        self.addCleanup(self.td.cleanup)

    def outs(self):
        paths = [self.dir / f"out{i}.lean" for i in range(len(self.FLAGS))]
        for p in paths:
            p.write_bytes(b"old")
        return paths

    def argv(self, paths, *extra):
        out = ["--csv", str(GOOD_CSV), "--csv-p5", str(P5_CSV),
               "--csv-dairy", str(DATA / "dairy_streams.csv"),
               "--csv-cpg", str(DATA / "cpg_bar_ingredients.csv"),
               "--csv-bio", str(DATA / "biosecurity_ration_stocks.csv")]
        for flag, p in zip(self.FLAGS, paths):
            out += [flag, str(p)]
        return out + list(extra)

    def test_validate_csv_checks_every_active_csv(self):
        bad = self.dir / "bad.csv"
        bad.write_bytes((DATA / "dairy_streams.csv").read_text(encoding="utf-8")
                        .replace("0.0370,0.0345", "NaN,0.0345", 1).encode("utf-8"))
        base = ["--validate-csv", "--csv", str(GOOD_CSV)]
        self.assertEqual(se.main(base + ["--csv-dairy", str(bad)]), 1)
        self.assertEqual(se.main(base + ["--csv-dairy", str(DATA / "dairy_streams.csv")]), 0)
        paths = self.outs()
        self.assertEqual(se.main(self.argv(paths, "--csv-dairy", str(bad))), 1)
        self.assertTrue(all(p.read_bytes() == b"old" for p in paths))

    def test_duplicate_destinations_rejected(self):
        paths = self.outs()
        paths[3] = paths[0]
        self.assertEqual(se.main(self.argv(paths)), 1)
        self.assertTrue(all(p.read_bytes() == b"old" for p in paths))

    def test_failure_at_every_position_writes_nothing(self):
        from unittest import mock
        for k, failing in enumerate(self.RENDERS):
            with self.subTest(position=failing):
                paths = self.outs()
                patches = [mock.patch.object(se, name, (lambda *a, **kw: ("new", {})))
                           for name in self.RENDERS if name != failing]

                fired = []

                def boom(*a, **kw):
                    fired.append(failing)
                    raise ValueError("injected failure")
                patches.append(mock.patch.object(se, failing, boom))
                for pt in patches:
                    pt.start()
                try:
                    self.assertEqual(se.main(self.argv(paths)), 1)
                finally:
                    for pt in patches:
                        pt.stop()
                self.assertEqual(fired, [failing])
                self.assertTrue(all(p.read_bytes() == b"old" for p in paths), failing)

    @unittest.skipUnless(HAVE_SCIPY, "needs scipy")
    def test_real_downstream_failures_keep_old_bytes(self):
        for name, old, new, flag, validator in (
                ("dairy_streams.csv", "0.0370,0.0345,0.0395", "0.0370,0.0345,0.0371", "--csv-dairy",
                 se.validate_dairy_csv),
                ("biosecurity_ration_stocks.csv", ",4.80,", ",0,", "--csv-bio", se.validate_bio_csv)):
            with self.subTest(csv=name):
                bad = _edited_csv(self.td.name, name, old, new)
                validator(bad)  # valid input: the failure happens while rendering
                paths = self.outs()
                self.assertEqual(se.main(self.argv(paths, flag, str(bad))), 1)
                self.assertTrue(all(p.read_bytes() == b"old" for p in paths))


class WR04AtomicCliPositive(unittest.TestCase):
    @unittest.skipUnless(HAVE_SCIPY, "needs scipy")
    def test_full_cli_regenerates_all_seven_identically(self):
        names = ("Witnesses.lean", "Phase4Witnesses.lean", "Phase5Witnesses.lean",
                 "Phase6Witnesses.lean", "Phase7Witnesses.lean", "Phase8Witnesses.lean",
                 "Phase8_1Witnesses.lean")
        with tempfile.TemporaryDirectory() as td:
            paths = [Path(td) / n for n in names]
            argv = ["--csv", str(GOOD_CSV), "--csv-p5", str(P5_CSV),
                    "--csv-dairy", str(DATA / "dairy_streams.csv"),
                    "--csv-cpg", str(DATA / "cpg_bar_ingredients.csv"),
                    "--csv-bio", str(DATA / "biosecurity_ration_stocks.csv")]
            for flag, p in zip(WR04AtomicCli.FLAGS, paths):
                argv += [flag, str(p)]
            self.assertEqual(se.main(argv), 0)
            for n, p in zip(names, paths):
                self.assertEqual(p.read_bytes(), (REPO / "RobustFormulation" / n).read_bytes(), n)
            self.assertEqual(sorted(x.name for x in Path(td).iterdir()), sorted(names))


class WRG02OptionACustomEmit(unittest.TestCase):
    """WR-07 + WR-G02 Option A in Phases 6-8.1: custom emissions bind `Frozen*` to independent
    canonical rows and add `Custom*` twins over the caller rows."""

    CASES = (
        ("dairy_streams.csv", "0.0010,0.0005,0.0015", "0.0010,0.0005,0.001455", "render_phase6",
         "Phase6Witnesses", "DairySiloSheet", "siloSheet", "canonicalStreams5",
         ("9388", "581", "5", "26", "0"),
         lambda m: se.check_frozen_dairy_silo_sheet(se.FROZEN_DAIRY_STREAMS, m),
         lambda ss, m: len(m) == 5 and se.check_designated_dairy_batch(
             se.DEFAULT_DAIRY_LIMITS, ss, m), se.load_dairy_streams),
        ("cpg_bar_ingredients.csv", "0.138,0.112,0.168", "0.138,0.11536,0.168", "render_phase7",
         "Phase7Witnesses", "CpgBatchSheet", "cpgBatchSheet", "canonicalBars7",
         ("1452/5", "173/10", "393/10", "144/5", "53/5", "111", "13/5"),
         lambda m: se.check_frozen_cpg_batch_sheet(se.FROZEN_CPG_INGREDIENTS, m),
         lambda ss, m: len(m) == 7 and se.check_designated_cpg_batch(
             se.DEFAULT_CPG_LIMITS, ss, m), se.load_cpg_ingredients),
        ("biosecurity_ration_stocks.csv", "0.120,0.100,0.140", "0.120,0.103,0.140",
         "render_phase8", "Phase8Witnesses", "BioDepotSheet", "bioDepotSheet", "canonicalStocks7",
         ("509/10", "349", "688/5", "238/5", "0", "8/5", "0"),
         lambda m: se.check_frozen_bio_depot_sheet(se.FROZEN_BIO_STOCKS, m),
         lambda ss, m: len(m) == 7 and se.check_designated_bio_depot_batch(
             se.DEFAULT_BIO_LIMITS, se.BASELINE_CAPS, ss, se.DEFAULT_BIO_DEPOT, m),
         se.load_bio_stocks),
        ("biosecurity_ration_stocks.csv", "0.036,0.026,0.046", "0.036,0.02678,0.046",
         "render_phase8_1", "Phase8_1Witnesses", "OpDepotSheet", "opGuardDepotSheet",
         "canonicalStocks7",
         ("63/2", "3439/10", "1439/10", "127/2", "0", "9/5", "161/10"),
         lambda m: se.check_frozen_op_depot_sheet(se.FROZEN_BIO_STOCKS, m),
         lambda ss, m: len(m) == 7 and se.check_designated_op_depot_batch(
             se.SPHERE_2018_BIO_LIMITS, se.RESILIENT_CAPS, se.DEFAULT_BIO_OP_SPEC, ss,
             se.RESILIENT_DEPOT, m), se.load_bio_stocks),
    )

    def test_option_a_rewrite_shape(self):
        for tm, dn, dt, c in (("LEAN_TEMPLATE_P6", "streams5", "List DairyStream", "FROZEN_DAIRY_STREAMS"),
                              ("LEAN_TEMPLATE_P7", "bars7", "List CpgIngredient", "FROZEN_CPG_INGREDIENTS"),
                              ("LEAN_TEMPLATE_P8", "stocks7", "List BioCommodity", "FROZEN_BIO_STOCKS"),
                              ("LEAN_TEMPLATE_P8_1", "stocks7", "List BioCommodity", "FROZEN_BIO_STOCKS")):
            t = getattr(se, tm)
            self.assertEqual("\n".join(se._decl_chunks(t)), t)
            new = se.option_a_template(t, dn, dt, c)
            self.assertNotIn("theorem frozen_", new)
            self.assertIn("theorem custom_", new)
            self.assertNotIn("def canonical", t)

    @unittest.skipUnless(HAVE_SCIPY, "needs scipy")
    def test_custom_modules_compile_and_match_python(self):
        texts = []
        with tempfile.TemporaryDirectory() as td:
            for (name, old, new, render, ns, sheet, canon_sheet, canon, m, frozen, custom,
                 load) in self.CASES:
                p = _edited_csv(td, name, old, new)
                text = getattr(se, render)(p)[0]
                self.assertIn("CUSTOM CSV", text.splitlines()[0])
                self.assertIn(f"def {canon}", text)
                mq = [Fraction(v) for v in m]
                self.assertFalse(frozen(mq))
                self.assertTrue(custom(load(p), mq))
                lst = "[" + ", ".join(m) + "]"
                texts.append(text + (
                    f"\nopen RobustFormulation.{ns} in\n"
                    f"example : checkFrozen{sheet} {lst} = false ∧ checkCustom{sheet} {lst} = true ∧\n"
                    f"    checkFrozen{sheet} {canon_sheet} = true := by decide +kernel\n"))
        for code, out in lean_check_many(texts):
            self.assertEqual(code, 0, out[-3000:])


class WR03MaterializeOnce(unittest.TestCase):
    """WR-03 + WR-G03: list, tuple, iterator and generator inputs give identical answers in
    every Phase 5-7 validator, row diagnostic, designated and frozen check."""

    @classmethod
    def setUpClass(cls):
        cls.I5 = se.load_slab_ingredients(P5_CSV)
        cls.S6 = se.load_dairy_streams(DATA / "dairy_streams.csv")
        cls.I7 = se.load_cpg_ingredients(DATA / "cpg_bar_ingredients.csv")

    def agree(self, f, *seqs, expect=None):
        makers = (list, tuple, lambda xs: iter(list(xs)), lambda xs: (x for x in list(xs)))
        results = []
        for mk in makers:
            try:
                results.append(("ok", f(*[mk(s) for s in seqs])))
            except ValueError:
                results.append(("ValueError", None))
        self.assertEqual(len(set(map(repr, results))), 1, results)
        if expect is not None:
            self.assertEqual(results[0], ("ok", expect))
        return results[0]

    def test_phase5(self):
        L, I, T = se.DEFAULT_LIMITS, self.I5, se.DEFAULT_TAUS
        risky = [Fraction("40.8"), Fraction("32.7"), *se.BATCH_5B1[2:]]
        self.agree(lambda i, m: se.plant_batch_failures(L, i, m), I, risky, expect=[8, 15])
        self.agree(lambda i, m: se.check_plant_batch(L, i, m), I, risky, expect=False)
        self.agree(lambda i, m: se.check_plant_batch(L, i, m), I, se.BATCH_5B1, expect=True)
        self.agree(lambda i, m, t: se.check_plant_batch(L, i, m, t), I, se.BATCH_5B1, T, expect=True)
        self.agree(lambda i, m, t: se.plant_inputs_valid(L, i, m, t, se.DEFAULT_BAND,
                                                         se.DEFAULT_BATCH_KG),
                   I, se.BATCH_5B1, T, expect=True)

    def test_phase6(self):
        L, S, T = se.DEFAULT_DAIRY_LIMITS, self.S6, se.DEFAULT_DAIRY_TAUS
        bad = [Fraction(10000), 0, 0, 0, 0]
        self.agree(lambda s, m: se.dairy_batch_failures(L, s, m), S, bad, expect=[6])
        self.agree(lambda s, m: se.dairy_batch_failures(L, s, m), S, se.SILO_SHEET, expect=[])
        for fn in (se.check_dairy_batch, se.check_designated_dairy_batch):
            self.agree(lambda s, m: fn(L, s, m), S, se.SILO_SHEET, expect=True)
            self.agree(lambda s, m: fn(L, s, m), S, bad, expect=False)
            self.agree(lambda s, m, t: fn(L, s, m, t), S, se.SILO_SHEET, T, expect=True)
        self.agree(se.check_frozen_dairy_silo_sheet, S, se.SILO_SHEET, expect=True)
        self.agree(se.check_frozen_dairy_silo_sheet, S, bad, expect=False)
        self.agree(lambda s, m, t: se.dairy_batch_inputs_valid(L, s, m, t, se.DEFAULT_DAIRY_BATCH),
                   S, se.SILO_SHEET, T, expect=True)

    def test_phase7(self):
        L, I, T = se.DEFAULT_CPG_LIMITS, self.I7, se.DEFAULT_CPG_TAUS
        bad = [Fraction(500), 0, 0, 0, 0, 0, 0]
        good = se.CPG_BATCH_SHEET
        self.agree(lambda i, m: se.cpg_batch_failures(L, i, m), I, bad,
                   expect=[4, 5, 6, 7, 9, 10, 11, 13, 14])
        self.agree(lambda i, m: se.cpg_batch_failures(L, i, m), I, good, expect=[])
        for fn in (se.check_cpg_batch, se.check_designated_cpg_batch):
            self.agree(lambda i, m: fn(L, i, m), I, good, expect=True)
            self.agree(lambda i, m: fn(L, i, m), I, bad, expect=False)
            self.agree(lambda i, m, t: fn(L, i, m, t), I, good, T, expect=True)
        self.agree(se.check_frozen_cpg_batch_sheet, I, good, expect=True)
        self.agree(se.check_frozen_cpg_batch_sheet, I, bad, expect=False)
        self.agree(lambda i, m, t: se.cpg_batch_inputs_valid(L, i, m, t, se.DEFAULT_CPG_BATCH),
                   I, good, T, expect=True)

    def test_non_sequences_rejected(self):
        for bad in (None, "40.9", b"x", {"a": 1}, 7):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    se.check_plant_batch(se.DEFAULT_LIMITS, self.I5, bad)
                with self.assertRaises(ValueError):
                    se.dairy_batch_failures(se.DEFAULT_DAIRY_LIMITS, self.S6, bad)
                with self.assertRaises(ValueError):
                    se.check_frozen_cpg_batch_sheet(self.I7, bad)


class WR13ImmutableConstants(unittest.TestCase):
    def test_no_mutable_uppercase_globals(self):
        import allergen_verify as av
        for mod in (se, av):
            bad = [n for n in dir(mod) if n.isupper()
                   and isinstance(getattr(mod, n), (list, set, dict, bytearray))]
            self.assertEqual(bad, [], mod.__name__)

    def test_constants_reject_mutation(self):
        with self.assertRaises(TypeError):
            se.DEFAULT_TAUS[0] = Fraction(0)
        with self.assertRaises(AttributeError):
            se.BATCH_5B1.append(Fraction(0))
        with self.assertRaises(TypeError):
            se.BATCH_5B2[0] = Fraction(0)
        with self.assertRaises(TypeError):
            se.REQUIRED_HEADERS[0] = "x"
        with self.assertRaises(AttributeError):
            se.VALID_ROLES.add("x")
        with self.assertRaises(AttributeError):
            se.VALID_PROTEIN_GROUPS.add("x")
        with self.assertRaises(TypeError):
            se.LEAN_ROLE["x"] = "y"
        with self.assertRaises(TypeError):
            se.CASE_C_PROTEIN_MIN["beef_80_20"] = Fraction(0)

    def test_explicit_taus_separate_from_default(self):
        I = se.load_slab_ingredients(P5_CSV)
        shifted = [Fraction(204, 5), Fraction(163, 5), Fraction(109, 5), Fraction(17, 10),
                   Fraction(8, 5), Fraction(3, 2)]
        self.assertFalse(se.check_plant_batch(se.DEFAULT_LIMITS, I, shifted))
        self.assertTrue(se.check_plant_batch(se.DEFAULT_LIMITS, I, shifted, [0] * 6))
        self.assertFalse(se.check_plant_batch(se.DEFAULT_LIMITS, I, shifted))


class WR02ExactLpMirror(unittest.TestCase):
    """WR-02: exact `m x n` shapes and strict exact-rational coercion in the LP mirror."""

    def test_float_ray_rejected(self):
        with self.assertRaises(ValueError):
            se.check_farkas_ineq(se.LP([[1.], [-1.]], [1, -1], [0]),
                                 [Fraction(1) + Fraction(1, 10**20), 1])
        with self.assertRaises(ValueError):
            se.LP([[1.], [-1.]], [1, -1], [0])

    def test_exact_ray_is_false(self):
        lp = se.LP([[1], [-1]], [1, -1], [0])
        self.assertFalse(se.check_farkas_ineq(lp, [Fraction(1) + Fraction(1, 10**20), 1]))
        self.assertTrue(se.check_primal_dual(lp, se.Certificate([1], [0, 0], 0)))

    def test_ragged_and_empty_shapes_rejected(self):
        with self.assertRaises(ValueError):
            se.LP([], [1], [0])
        with self.assertRaises(ValueError):
            se.LP([[1, 2], [3]], [1, 1], [0, 0])
        with self.assertRaises(ValueError):
            se.LP([[1]], [1, 2], [0])
        ok = se.LP([], [], [0])
        self.assertTrue(se.check_primal_dual(ok, se.Certificate([0], [], 0)))
        self.assertFalse(se.check_primal_dual(ok, se.Certificate([0, 0], [], 0)))

    def test_bad_scalars_rejected(self):
        for bad in (True, 1.0, decimal.Decimal("NaN"), decimal.Decimal("Inf"), "1", None):
            with self.subTest(bad=bad):
                with self.assertRaises(ValueError):
                    se.LP([[bad]], [1], [0])
                with self.assertRaises(ValueError):
                    se.Certificate([bad], [0], 0)
                with self.assertRaises(ValueError):
                    se.check_farkas_ineq(se.LP([[1]], [1], [0]), [bad])
                with self.assertRaises(ValueError):
                    se.dot([bad], [1])
        self.assertEqual(se.LP([[decimal.Decimal("0.5")]], [1], [0]).A, ((Fraction(1, 2),),))

    def test_unset_records_rejected(self):
        bare_lp = object.__new__(se.LP)
        bare_cert = object.__new__(se.Certificate)
        good = se.Certificate([1], [0, 0], 0)
        with self.assertRaises(ValueError):
            se.check_primal_dual(bare_lp, good)
        with self.assertRaises(ValueError):
            se.check_farkas_ineq(bare_lp, [1, 1])
        with self.assertRaises(ValueError):
            se.check_primal_dual(se.LP([[1], [-1]], [1, -1], [0]), bare_cert)
        with self.assertRaises(ValueError):
            se.check_primal_dual(se.LP([[1], [-1]], [1, -1], [0]), "cert")

    def test_helpers_reject_length_mismatch(self):
        with self.assertRaises(ValueError):
            se.dot([1, 2], [1])
        with self.assertRaises(ValueError):
            se.mat_vec([[1, 2]], [1])
        with self.assertRaises(ValueError):
            se.vec_mat([1], [[1], [2]], 1)
        with self.assertRaises(ValueError):
            se.vec_mat([1, 1], [[1], [2, 3]], 1)
        self.assertEqual(se.vec_mat([1, 1], [[1], [2]], 1), [Fraction(3)])

    def test_records_are_immutable_tuples(self):
        lp = se.LP([[1, 2]], [1], [0, 0])
        self.assertIsInstance(lp.A, tuple)
        self.assertIsInstance(lp.A[0], tuple)
        with self.assertRaises(TypeError):
            lp.A[0][0] = 5
        cert = se.Certificate([1], [0], 0)
        self.assertIsInstance(cert.x, tuple)
        self.assertEqual(cert.obj, Fraction(0))


if __name__ == "__main__":
    unittest.main()
