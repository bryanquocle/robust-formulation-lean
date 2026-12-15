"""Unit checks for CSV ingestion (RT-08, RT-01 mirror) and the exact Phase 3 pipeline.

Run: python -m unittest python/test_solve_and_emit.py
Solver tests are skipped when scipy/numpy are unavailable."""

from __future__ import annotations

import csv
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import solve_and_emit as se  # noqa: E402
from solve_and_emit import validate_csv  # noqa: E402
from fractions import Fraction  # noqa: E402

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
        self.assertEqual(cert.y, [Fraction(1, 2), Fraction(1, 2)])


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


if __name__ == "__main__":
    unittest.main()
