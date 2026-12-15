# Phase 5 Gate 3 audit for Gemini

Reviewed local main at `4c6ea8164e99e91cdda0bff485f8856c139c30f6`. **Hold Python preflight parity on P5-01.** No counterexample to the frozen Lean results or their stated soundness implications surfaced. All findings are open for Gemini disposition. Severity reflects downstream reliance. P5-01 and P5-04 concern Python behavior. The remaining items delimit what the interfaces and physical assumptions certify.

Run `lake env lean audits/phase-5/Phase5Attack.lean` from the repository root. All attack examples use kernel reduction or ordinary proofs. Line references below abbreviate `RobustFormulation/` for production Lean files and `audits/phase-5/Phase5Attack.lean` as Attack. The Python replay at the end uses in-memory inputs only.

## P5-01 · High · Python can pass a failing batch by shrinking or reversing its error box

**Evidence** — `python/solve_and_emit.py:1457-1464,1471-1502,1554-1560`, `python/test_solve_and_emit.py:497-507`, `OperationalMargins.lean:264-275,305-335`, `ResidualSlab.lean:280-286`, `Phase5Regressions.lean:128-140`, Attack:7-35,155-159.

For [40.8,32.7,21.7,1.7,1.6,1.5] kg Python flags rows 8 and 15 at 100 kg. Pass `batch=1` without changing the masses and Python returns true. The seasoning denominator remains 100 while weighing errors use 1. Negating all default tolerances also returns true. At six tolerances of −1 even the zero-meat, 20% SPI slurry passes. A duplicate beef line with zero mass, zero tolerance and residual [0.009,0.012] passes despite conflict with the original. The lower-level LP builder silently equates an empty tolerance list with six zeros via zip.

**Impact** — Attack:17-29 gives a slab-valid lot and an in-tolerance weighing [40.75,32.75,21.65,1.69,1.59,1.49] kg. At Y = 0.88 the finished fat fraction is 527851/1758592 ≈ 30.01555%, above the [§319.180(a) ceiling](https://www.law.cornell.edu/cfr/text/9/319.180). Lean rejects the malformed inputs and returns indeterminate for the correctly declared risky sheet. The committed generator calls use defaults. These attacks concern Python reuse and preflight.

**Accept when** Python rejects malformed batch totals, scales, limits, duplicate metadata and dimensions before row arithmetic, including short or long tolerance vectors in LP construction. Mirror the Lean negative cases in Python, require the risky sheet to fail, and preserve both frozen positive sheets and emitted bytes.

## P5-02 · Medium · Scale certificates can be reused at a different absolute precision and off grid

**Evidence** — `SPEC.md:142-143`, `OperationalMargins.lean:79-87,157-169,264-289,316-335`, `Phase5Witnesses.lean:130-142`, Attack:37-55.

Change only batchMassKg to 10. The same scaleCert passes and batch1 divided by ten verifies. The implied device errors are now 5 g and 1 g. Keep the original 50 g and 10 g by multiplying taus by ten and the verdict becomes indeterminate. A +10 g seasoning error alone gives 16/1001 ≈ 1.5984%, above 1.55%. Separately, changing the first two 100 kg entries to 40.901 and 32.599 kg still verifies.

**Impact** — Generic fractional robustness is valid. A verified result alone cannot establish device suitability, line-to-device assignment or 0.1 kg representability. The published sheets themselves satisfy the grid.

**Accept when** designated sheet checks establish the declared mass, ordered per-line absolute errors, band and grid. Preserve fractional use for general callers. Test both 10 kg interpretations, swapped major/minor tolerances and the off-grid pair.

## P5-03 · Medium · Negative lower masses can cause avoidable rejection

**Evidence** — `SPEC.md:134`, `SlabCore.lean:205-210,253-280`, `OperationalMargins.lean:233-241,277-289,303-329`, `ResidualSlab.lean:527-528`, Attack:57-71.

Append an identical beef line with zero target and move the original beef tolerance to it. The extended primal and unchanged dual pass with x₆ = 0 < τ₆. For a second test fix batch1 exactly and allow only this extra line ±0.6 kg. Row 15 has 0.024 kg slack. Testing −0.6 subtracts 0.0496 × 0.6 = 0.02976 kg. The sheet is indeterminate. On the admissible interval [0,0.6] every shifted row passes, as checked by recentering only the row calculation at 0.3 ± 0.3 kg. The original target and its exact seasoning stay fixed.

**Impact** — The positive denominator and nonnegative realized masses protect soundness. The optimality comparison covers the shifted LP. The larger signed box can exclude physically robust alternatives.

**Accept when** either make the §8 domain x ≥ τ explicit at the intended entry points or account for the zero floor in physical sheet checks and qualify LP optimality accordingly. Regress both examples and equality at zero.

## P5-04 · Medium · CSV nominal residual can contradict mass closure without changing the certificate

**Evidence** — `data/sausage_ingredients_p5.csv:2`, `python/solve_and_emit.py:1278-1302,1313-1318,1525-1531`, `ResidualSlab.lean:738-745,758-764`, `Phase5Witnesses.lean:25-30,44-51`, Attack:73-78.

Change only beef residual_nom from 0.010 to 0.012. The validator accepts 0.990 + 0.012 = 1.002 because it checks interval membership separately. The loaded ingredients compare equal. The nominal checker binds four components and the residual interval. The designated PoR remains bound to the same mathematical instance.

**Impact** — A conflicting nominal COA field survives ingestion without affecting the reported PoR. The checked-in nominal closes correctly.

**Accept when** the CSV contract either requires exact nominal closure and rejects this mutation or explicitly designates this field as independent advisory data and surfaces the discrepancy. Keep the original PoR regression.

## P5-05 · Medium · Case C rescue depends on a residual ceiling that ash alone cannot establish

**Evidence** — `data/sausage_ingredients_p5.csv:2-3,5-7`, `SPEC.md:137,147-148`, `Phase5Witnesses.lean:87-125`, Attack:80-100,167-174.

The [USDA FDC 2514744 entry](https://fdc.nal.usda.gov/food-details/2514744/nutrients) ([tabulated values](https://fooddata.the50.store/foods/2514744-beef-ground-80-lean-meat-20-fat-raw)) gives rounded 80/20 ground beef averages per 100 g. Fat 19.4, water 62.8 and protein 17.5 with model salt zero fit the component box. Ash 0.828 lies in the CSV band, yet the complement is 0.3%, outside it. These averages illustrate a closure discrepancy. They do not represent a paired trim lot or validate pork trim limits.

Raising just widened beef residual.hi from 1.2% to 1.3% lowers minimum protein from 12.8% to 12.7% and turns the existing rescue blend indeterminate. This says nothing about reoptimized feasibility. C5 admits beef (22,69.2,8,0)% and pork (53,41.2,5,0)%. Attack checks simultaneous attainment of row 13 across ingredients and a separate realization for salt row 18. The other nonzero ray rows 0, 5 and 6 depend only on weights. No unattainable support value was needed for the ray.

**Impact** — C5 is a mass-consistent stress case. Supplier occurrence and the beef and pork closure bands require separate evidence. Residual excludes explicitly counted salt, so total ash cannot simply be added to measured NaCl.

**Accept when** identify synthetic bounds as assumptions and require paired same-basis component data and a salt/ash accounting convention before supplier claims. Keep the 1.3% sensitivity and C5 row witnesses.

## P5-06 · Medium · Fixed target and yield leave finished composition and cure claims conditional

**Evidence** — `SPEC.md:85,88,142,154`, `OperationalMargins.lean:91-99,323-329`, `Phase5Witnesses.lean:148-156,185-194`, `python/solve_and_emit.py:1779-1781`, Attack:21-25,52-55,102-112.

At 1.49 kg seasoning with all other batch1 masses fixed the realized fraction is 149/9999, inside the band and below 1.5%. The exact target prevents planned underweight. Aggregate spice mass cannot establish active cure compliance under [§319.180(a)](https://www.law.cornell.edu/cfr/text/9/319.180). The phrase “statutory L” also includes house constraints and leaves out [§318.22 laboratory determinations](https://www.law.cornell.edu/cfr/text/9/318.22).

At Y = 0.92 the Attack lot contains 11.064 kg raw protein per 100 kg. Replacing 30 g of water loss with Group 1 protein loss leaves 11.034 kg, below the 11.04 kg house floor. At fixed yield, replacing water loss with equal fat loss leaves fat plus added water unchanged. The protein substitution raises the combined fraction by 5 × 0.0003 / 0.92. This sensitivity test makes no claim about typical drip or a regulatory breach.

**Accept when** generated comments identify modeled limits, target versus realized band and moisture-only retention. Keep the §8 exclusions visible beside any plant interpretation. Verify the two loss substitutions as distinct sensitivity cases.

## P5-07 · Low · Direct signed margins can relax the benchmark

**Evidence** — `SPEC.md:141`, `OperationalMargins.lean:37-49,68-75,316-335`, `Checker.lean:76-81`, `python/solve_and_emit.py:1436-1441`, Attack:114-120,161-165.

Set fatMargin and proteinMargin to −0.001 and all other fields to zero. checkMarginsNonneg fails, yet directly passing tightenLimits to the generic evaluator verifies P5-01's risky sheet under altered limits. Conversely a +0.31 fat margin or +0.01 lower salt margin passes the sign check but produces invalid limits that Lean rejects.

**Impact** — The monotonicity theorem correctly requires nonnegative margins. The resulting limits alone carry no proof of tightening. The default witness supplies the premise.

**Accept when** §8 states the sign premise and any benchmark guardband path validates both the margin record and resulting limits. Preserve custom-limit evaluation as a separate claim.

## Controls and reproduction

Attack:121-153 probes malformed rays, invalid weights, nominal certificate substitution, positive epsilon, missing taus, zero dimension and a mixed-sign degenerate face. See `ResidualSlab.lean:672-681`, `Checker.lean:226-230`, `SlabCore.lean:91-111,151-159,191-196`. A bad ray cannot establish infeasibility. A passing blend ignores an unused ray. No nominal substitution or empty-slab bypass surfaced.

Independent Python Fraction checks compared both extrema to vertex enumeration on 400 seeded cases (seed 481, dimensions 0–5). Enumerate box corners and each intersection of a box edge with either sum face. All matched. For a valid slab the dual objective is convex piecewise affine with breakpoints at zero and the coefficients. Feasibility bounds the two tails below, so a minimum occurs at a breakpoint. The Lean inequalities alone do not assert general attainment.

Run the following with `python -B -` from the repo root via stdin.

```python
import sys
from fractions import Fraction as F
from io import StringIO
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0, "python")
import solve_and_emit as s

p = Path("data/sausage_ingredients_p5.csv")
I, L, T = s.load_slab_ingredients(p), s.DEFAULT_LIMITS, s.DEFAULT_TAUS
B = [F("40.8"), F("32.7"), *s.BATCH_5B1[2:]]
assert s.plant_batch_failures(L, I, B) == [8, 15]
assert not s.check_plant_batch(L, I, B)
assert s.check_plant_batch(L, I, B, batch=1)
assert s.check_plant_batch(L, I, B, [-t for t in T])
D = [0, 0, F("76.8"), 20, F("1.7"), F("1.5")]
assert s.check_plant_batch(L, I, D, [-1]*6)
dup = s.SlabIngredient(I[0].ing, (F(".009"), F(".012")))
assert s.check_plant_batch(L, I+[dup], s.BATCH_5B1+[0], T+[0])
def lp(t):
    return s.build_scale_slab_lp(L, I, t, s.DEFAULT_BAND)
assert lp([]) == lp([0]*6)
data = p.read_text(encoding="utf-8").replace("0.010,0.008", "0.012,0.008", 1)
with patch.object(Path, "open", lambda *a, **k: StringIO(data)):
    assert s.validate_p5_csv(p)[0]["residual_nom"] == "0.012"
    assert s.load_slab_ingredients(p) == I
```
