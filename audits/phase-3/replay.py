"""Baseline red-team reproducer for aa20710. Failures after remediation are expected."""
import csv
import subprocess
import sys
from dataclasses import replace
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import scipy

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "python"))
import solve_and_emit as m

CSV = ROOT / "data/sausage_ingredients.csv"
SOURCE = ROOT / "RobustFormulation/Witnesses.lean"
L = m.DEFAULT_LIMITS


def check(condition, msg):
    if not condition:
        raise AssertionError(msg)


def compile_case(path):
    subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, check=True)
    print("Lean accepted", path.name)


def mutate(tmp, label, edits):
    text = SOURCE.read_text(encoding="utf-8")
    for old, new in edits:
        check(text.count(old) == 1, f"{label}: fixture changed: {old}")
        text = text.replace(old, new)
    path = tmp / (label + ".lean")
    path.write_text(text, encoding="utf-8")
    compile_case(path)


def optimum(lp):
    result = m.highs(lp)
    check(result.success, result.message)
    return m.exact_vertex(lp, result).obj


def expected_failure(fn, phrase):
    try:
        fn()
    except ValueError as exc:
        check(phrase in str(exc), str(exc))
        print("Observed:", exc)
    else:
        raise AssertionError(f"Baseline did not reproduce: {phrase}")


def replay(tmp):
    print("SciPy", scipy.__version__)
    ingredients = m.load_ingredients(CSV)
    control = tmp / "Control.lean"
    a = m.run_pipeline(CSV, control)
    check(a["por"] == Q(171720758689, 262600000000), "unexpected benchmark")
    compile_case(control)
    print("Baseline premium", a["por"], float(a["por"]))

    # P3-01: model a faulty emitter after validation, not a normal CSV import.
    beef = ingredients[0]
    altered = replace(beef, nominal=(Q(".17"), *beef.nominal[1:]))
    check(altered.nominal[0] < beef.fat[0], "nominal inside box")
    outside = tmp / "Outside.lean"
    with patch.object(m, "load_ingredients", return_value=[altered, *ingredients[1:]]):
        b = m.run_pipeline(CSV, outside)
    check(b["robust_obj"] == a["robust_obj"] and b["por"] > a["por"], "baseline binding")
    compile_case(outside)
    print("P3-01 premium", b["por"], float(b["por"]))

    # P3-02: a superset of the residual-constrained lots suffices for this test.
    wide = m.widen(ingredients)
    floor = 1 - wide[0].fat[1] - wide[0].moisture[1] - Q(".02")
    check(floor == Q(".12"), "unexpected protein floor")
    wide[0] = replace(wide[0], protein=(floor, wide[0].protein[1]))
    x = list(map(Q, [".968", "0", "0", "0", ".017", ".015"]))
    lp = m.build_robust_lp(L, wide)
    check(all(v >= rhs for v, rhs in zip(m.mat_vec(lp.A, x), lp.b)), "restricted blend")
    print("P3-02 all", len(lp.b), "rows pass with conditional beef protein floor", floor)

    # P3-03: duplicate header, conflicting beef maximum.
    with CSV.open(encoding="utf-8", newline="") as fp:
        rows = list(csv.reader(fp))
    idx = rows[0].index("fat_max")
    shadow = tmp / "shadow.csv"
    with shadow.open("w", encoding="utf-8", newline="") as fp:
        csv.writer(fp).writerows([["0.32" if j == 1 else row[idx], *row]
                                 for j, row in enumerate(rows)])
    check(m.load_ingredients(shadow)[0].fat[1] == Q(".22"), "header precedence")
    dup = tmp / "Shadow.lean"
    m.run_pipeline(shadow, dup)
    check(dup.read_bytes() == control.read_bytes(), "different emissions")
    print("P3-03 identical emission, alternate fat at low yield",
          float((Q(".264") + a["robust_x"][0] / 10) / L.y_lo))

    # P3-04: independent mutations. Keep the tracked witness untouched.
    mutate(tmp, "MeatInD", [("def caseDWeights : List Rat := [(0), (0), (96/125)",
                             "def caseDWeights : List Rat := [(1/5), (0), (71/125)")])
    mutate(tmp, "ChangedC", [("⟨(2/25), (9/50)⟩", "⟨(7/100), (9/50)⟩")])

    # P3-05: dual-checked sensitivity runs, not new Lean theorems.
    y = Q(".90")
    yonly = optimum(m.build_robust_lp(L, list(map(m.nominal_ingredient, ingredients))))
    coa = optimum(m.build_robust_lp(replace(L, y_lo=y, y_hi=y), ingredients))
    lp = m.build_robust_lp(L, ingredients)
    # Rows 10..13 use -(fat+water-4*protein) on the two group-1 meats.
    # At minimum protein the new fat+water cap is attainable in both boxes.
    for j, meat in enumerate(ingredients[:2]):
        f, w, p = meat.fat[1], meat.moisture[1], meat.protein[0]
        check(meat.moisture[0] <= 1-f-p <= w, "endpoint not attainable")
        for k in range(10, 14):
            check(lp.A[k][j] == 4*p-f-w, "row order changed")
            lp.A[k][j] += f+w+p-1
    coupled = optimum(lp)
    check((yonly, coa, coupled) == (Q(1040925273,325000000), Q(29285392711,8080000000),
                                    Q(2319860921,650000000)), "sensitivity changed")
    print("P3-05 yield only, COA only, coupled", yonly, coa, coupled)
    print("Coupled premium", float(coupled-a["nominal_obj"]), "common-yield premium", float(a["por"]/y))

    # P3-06: ordinary nominal ingredients, adverse yield. Then a separate lean replay.
    nom = [i.nominal for i in ingredients]
    tests = m.compliance_conjuncts(L, ingredients, a["nominal_x"], nom, L.y_lo)
    check(not tests[5] and not tests[6], "expected SPI and fat failures")
    print("P3-06 nominal fat at low yield", m.dot(a["nominal_x"], [c[0] for c in nom])/L.y_lo)
    mutate(tmp, "BalancedB", [("⟨(11/50), (16/25), (4/25)", "⟨(11/50), (61/100), (4/25)"),
                              ("⟨(53/100), (21/50), (9/100)", "⟨(53/100), (37/100), (9/100)")])

    # P3-07 and P3-08: exact positive controls plus failed retrieval.
    lp = m.LP([list(map(Q, row)) for row in [[1,1,-1],[1,-1,1]]], [Q(1)]*2, list(map(Q,[1,0,0])))
    cert = m.Certificate(list(map(Q,[1,0,0])), [Q(1,2)]*2, Q(1))
    check(m.check_primal_dual(lp, cert), "bad control certificate")
    result = m.highs(lp)
    check(result.success, result.message)
    expected_failure(lambda: m.exact_vertex(lp, result), "exact certificate reconstruction failed")
    tiny = m.LP([[Q(1)], [Q(-1)]], [Q(1), Q("-.9999999999")], [Q(1)])
    check(m.check_farkas_ineq(tiny, [Q(1), Q(1)]), "bad control ray")
    expected_failure(lambda: m.farkas_ray(tiny), "no Farkas ray")
    print("P3-01 through P3-08 reproduced on the baseline.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="p3audit") as temporary:
        replay(Path(temporary))
