# Phase 5 Gate 3 — Independent Adjudication Report

**Date:** 2026-12-14
**Auditor Role:** Independent mathematical auditor, regulatory reviewer, and repository integration lead (Gemini)
**Repository / Branch:** `C:\Users\bryan\dev\robust-formulation-lean` (`main`, local, unpushed)
**Implementation Baseline:** `4c6ea81` (`4c6ea8164e99e91cdda0bff485f8856c139c30f6`)
**Adversarial Audit Commit Reviewed:** `f26fd60` (`f26fd60da03b513c2b2fa90d956e800cd864e951`)

---

## 1. Independent Baseline Reproduction

All baseline checks were executed independently on commit `f26fd60` before writing this report:
- **Git status & log:** Working tree clean on `main`; `HEAD` is `f26fd60da03b513c2b2fa90d956e800cd864e951`, directly above `4c6ea81`.
- **`lake build`:** Exit `0` (`38 jobs`, `0` errors, `0` warnings).
- **`lake env lean RobustFormulation/AxiomAudit.lean`:** Exit `0`, `272` theorems verified using standard axioms only (`0` `sorryAx`, `0` `ofReduceBool`, `0` `native_decide`, `0` `trustCompiler`).
- **`lake env lean audits/phase-5/Phase5Attack.lean`:** Exit `0` (all executable Gate 3 Lean witnesses compiled cleanly).
- **`C:\Users\bryan\anaconda3\python.exe -m unittest python/test_solve_and_emit.py`:** Passed `62/62 OK` (`0` skips, `1.836s`) with conda `Library\bin` on `PATH` (SciPy `1.7.1`).
- **Independent Python counterexample replay (`Phase5-Handoff.md` lines 88–114):** Every assertion reproduced cleanly. Additional checks independently verified:
  - Adversarial in-tolerance weighing `[40.75, 32.75, 21.65, 1.69, 1.59, 1.49]` kg yields exact finished fat fraction `527851/1758592` (`≈ 30.01555% > 30%`, `9 CFR 319.180(a)` ceiling).
  - `build_scale_slab_lp` silently truncates over-long tolerance vectors (`T + [999]`) identically to short ones (`[]`) via `zip`.
  - Case C rescue re-optimized at `beef residual.hi = 1.3%` remains **feasible** at `60759638407/12636500000` (`$4.808265/kg`), staying feasible up to `beef residual.hi = 4.0%` (`$6.033397/kg`) and turning infeasible between `4.0%` and `5.0%`.

---

## 2. Executive Summary Disposition Matrix

| ID | ChatGPT Reported Severity | Independent Severity | Disposition | Blocks Phase 5 Closure? | Affected Layer / Impact Area |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **P5-01** | High | **High** | **ACCEPT — BLOCKING** | **Yes** | Python preflight input validation & Lean parity |
| **P5-02** | Medium | **Low–Medium** | **ACCEPT — NONBLOCKING** | No | Benchmark identity, device precision & grid binding |
| **P5-03** | Medium | **Low–Medium** | **ACCEPT — DOCUMENTATION** *(clipped LP deferred)* | No | Physical interpretation of weighing domain & LP optimality scope |
| **P5-04** | Medium | **Medium** | **ACCEPT — NONBLOCKING** | No | Synthetic CSV nominal closure & data validation |
| **P5-05** | Medium | **Medium** | **ACCEPT — DOCUMENTATION** *(paired COA deferred)* | No | Scientific justification of residual intervals & C5 scope |
| **P5-06** | Medium | **Medium** | **ACCEPT — DOCUMENTATION** *(drip/solids loss deferred)* | No | Regulatory vs. house spec labeling & shrink assumptions |
| **P5-07** | Low | **Low** | **ACCEPT — NONBLOCKING** | No | Ergonomics of guardband entry points & custom-limit guard |

### Integrity Verdict
- **Lean Soundness & Benchmark Optimality:** **COMPLETELY INTACT.** No finding invalidates any Lean theorem (`SlabCore`, `ResidualSlab`, `OperationalMargins`), any of the five frozen v1/Phase 4 benchmark constants, or any of the seven verified Phase 5 benchmark constants.
- **Closure Status:** **Phase 5 MUST REMAIN OPEN pending remediation**, specifically because **`P5-01`** is a release-blocking input-validation divergence in `python/solve_and_emit.py`.

---

## 3. Finding-by-Finding Adjudication (Full 9-Item Assessment)

### P5-01 — Python and Lean Preflight Validation Divergence
1. **Independent reproduction result:** Reproduced completely via `lake env lean audits/phase-5/Phase5Attack.lean` (`ATTACK_EXIT=0`), `Phase5-Handoff.md` Python replay lines 88–114, and independent `python/solve_and_emit.py` checks (`T + [999]`). Risky sheet `[40.8, 32.7, 21.7, 1.7, 1.6, 1.5]` kg fails rows `[8, 15]` at `100 kg` and admits adversarial weighing `[40.75, 32.75, 21.65, 1.69, 1.59, 1.49]` kg yielding finished fat `527851/1758592` (`≈ 30.01555% > 30%`), yet Python `check_plant_batch` returns `True` for `batch=1`, negated `taus`, Case D meatless slurry `[0, 0, 76.8, 20, 1.7, 1.5]` with `[-1]*6`, and duplicate `beef` with mismatched residual `[0.009, 0.012]`; `build_scale_slab_lp` equates `taus=[]` and `taus=T+[999]` cleanly via `zip`. Meanwhile Lean's `evaluatePlantBatch` returns `.invalid` on every malformed case and `.indeterminate` on the risky sheet.
2. **Exact source file and line references:**
   - `python/solve_and_emit.py:1457–1464` (`build_scale_slab_lp`), `1471–1503` (`plant_batch_failures`, `check_plant_batch`), `1554–1560` (`run_pipeline_phase5`)
   - `python/test_solve_and_emit.py:497–508` (`test_plant_batches`)
   - `RobustFormulation/OperationalMargins.lean:264–276` (`checkScaleValid`), `305–336` (`checkPlantInputsValid`, `checkPlantBatch`, `evaluatePlantBatch`)
   - `RobustFormulation/ResidualSlab.lean:280–286` (`checkSlabDuplicatesConsistent`, `checkSlabBlendValid`)
   - `RobustFormulation/Phase5Regressions.lean:128–140`; `audits/phase-5/Phase5Attack.lean:7–35, 155–159`
3. **Root cause:** Commit `4c6ea81` fixed `checkScaleValid` and `checkPlantInputsValid` in Lean ([OperationalMargins.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/OperationalMargins.lean)), but those guards were not mirrored in Python's preflight functions (`check_plant_batch`, `plant_batch_failures`, `build_scale_slab_lp`). Additional independent omissions discovered during review:
   - `build_scale_slab_lp` silently truncates *over-long* `taus` as well as short `taus` via `zip(a, taus)`.
   - `plant_batch_failures` silently truncates mismatched `masses`/`taus` via `zip(a, masses, taus)`.
   - Python lacks `limits_valid(lim)` mirroring Lean's `checkYieldGuard` + `checkLimitsValid` ([Checker.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/Checker.lean)).
   - Python lacks `slab_duplicates_consistent(ings)` mirroring Lean's `checkSlabDuplicatesConsistent` (so inconsistent duplicate residuals pass programmatic Python API calls even though `validate_csv` blocks duplicate names on CSV ingest).
   - `check_plant_batch` fails to check `batch > 0`, `sum(masses) == batch`, `all(t >= 0)`, `sum(taus) < 1`, and `band >= 0`.
4. **Mathematical or regulatory significance:** Any Python caller using `check_plant_batch` or `build_scale_slab_lp` programmatically as a pre-screen or solver driver can accept an illegal meatless slurry or a sheet whose in-tolerance physical weighing violates the `9 CFR 319.180(a)` `30%` fat ceiling.
5. **Affected aspect:** **Input validation and Python–Lean parity.** Lean kernel soundness and emitted witnesses are unaffected (`run_pipeline_phase5` uses valid defaults).
6. **Disposition & severity:** **`ACCEPT — BLOCKING`** | **High**.
7. **Required remediation (Track A):** Implement strict Python validation parity: `limits_valid`, `slab_duplicates_consistent`, `scale_valid`, and `plant_inputs_valid`, raising `ValueError` in `build_scale_slab_lp` / `plant_batch_failures` (on malformed `lim`, `ings`, `taus`, `masses`, `band`, `batch`) and returning `False` cleanly in `check_plant_batch` before row arithmetic.
8. **Regression tests & acceptance criteria:** Mirror Lean regressions (a)–(f) plus `batch=1`, duplicate inconsistent beef, short/long `taus` in `build_scale_slab_lp` / `plant_batch_failures`, invalid `lim`, and confirmation that `risky = [40.8, 32.7, 21.7, 1.7, 1.6, 1.5]` fails with rows `[8, 15]`.
9. **Benchmark / theorem impact:** None. Preserves all 12 benchmark rationals and existing theorem signatures.

---

### P5-02 — Fractional Scale Tolerances, Absolute Device Precision & Grid Representability
1. **Independent reproduction result:** Reproduced in `Phase5Attack.lean:37–55`. Scaling both `batchMassKg` and `batch1` down 10× (`ten`) passes (`5 g`/`1 g` scale errors); holding `50 g`/`10 g` absolute errors on `10 kg` (`device`, `taus * 10`) returns `.indeterminate` because a `+10 g` seasoning overshoot yields `16/1001 ≈ 1.5984% > 1.55%`; off-grid `fine` (`[40.901, 32.599, ...]`) passes `.verified`.
2. **Exact source file and line references:** `SPEC.md:142–143`; `OperationalMargins.lean:79–87, 157–169, 264–290, 316–336`; `Phase5Witnesses.lean:130–142`; `Phase5Attack.lean:37–55`.
3. **Root cause:** Generic `ScaleSpec` and `evaluatePlantBatch` deliberately parameterize tolerances as dimensionless fractions of `batchMassKg` without restricting to a designated rounding grid or absolute scale resolution.
4. **Mathematical or regulatory significance:** Fractional robustness is scale-invariant and mathematically exact, whereas plant deployment requires knowing both the absolute scale resolution per ingredient line (`±50 g` vs `±10 g`) and whether a sheet lies on a `0.1 kg` scoop/scale grid.
5. **Affected aspect:** **Certificate/benchmark identity and physical operability representability.** Lean soundness is unaffected.
6. **Disposition & severity:** **`ACCEPT — NONBLOCKING`** | **Low–Medium**.
7. **Required remediation (Track B):** Preserve generic `evaluatePlantBatch` and `checkScaleSlabOptimal` for arbitrary custom scales, and add a designated benchmark sheet validator (`checkOnGrid`, `checkDesignatedPlantSheet`, `evaluateDesignatedPlantSheet`) binding `batchMassKg = 100`, ordered absolute tolerances `[5/100, 5/100, 5/100, 1/100, 1/100, 1/100]` kg (`[5/10000]*3 ++ [1/10000]*3`), `seasoningBand = 5/10000`, `ings5`, and `0.1 kg` grid (`(m * 10).den = 1`).
8. **Regression tests & acceptance criteria:** Prove `batch1` and `batch2` pass `evaluateDesignatedPlantSheet`, while `ten` (`10 kg`), swapped major/minor tolerances, and off-grid `fine` return `.invalid` / `false` under the designated predicate while preserving generic `evaluatePlantBatch` behavior.
9. **Benchmark / theorem impact:** Additive wrappers only; preserves all 12 benchmark rationals.

---

### P5-03 — Negative Lower Mass Bounds When `x_j < τ_j`
1. **Independent reproduction result:** Reproduced in `Phase5Attack.lean:57–71`. Adding a duplicate zero-target beef line with moved `τ_6 = 6/1000` (`zeroLine`, `[ -0.6, 0.6 ]` kg) evaluates `.indeterminate` on row 15 (`0.024 - 0.0496 * 0.6 = -0.00576 < 0`), while recentering the row evaluation to `[0, 0.6]` kg (`0.3 ± 0.3`, `halfLine`) passes `checkPlantRows`.
2. **Exact source file and line references:** `SPEC.md:134`; `SlabCore.lean:205–210, 253–280`; `OperationalMargins.lean:233–241, 277–290, 303–336`; `ResidualSlab.lean:527–528`; `Phase5Attack.lean:57–71`.
3. **Root cause:** `symMassBox_ratio_ge` / `checkPlantRows` relax `[max(0, x_j - τ_j), x_j + τ_j]` to the symmetric box `[x_j - τ_j, x_j + τ_j]` so the LP shift `∑ |a_j - rhs| τ_j` remains linear in `x` without `max(0, x_j - τ_j)` kinks.
4. **Mathematical or regulatory significance (Deep Scrutiny Ruling):**
   - *Soundness:* 100% intact because physically valid weighings satisfy `0 ≤ μ_j` and `[max(0, x_j - τ_j), x_j + τ_j] ⊆ [x_j - τ_j, x_j + τ_j]`.
   - *Exactness & LP Optimality:* Exact when `x_j ≥ τ_j` for all `j`; strictly conservative when `x_j < τ_j` and `τ_j > 0`. LP optimality (`checkScaleSlabOptimal`) certifies optimality over the declared 24-row affine shifted LP, not over the nonconvex/piecewise clipped nonnegative box.
   - *Design choice:* Do **NOT** require `x_j ≥ τ_j` globally (that would wrongly forbid legitimate zero-use optional ingredients when `τ_j = 0`, such as zero poultry in beef/pork sausage), and do **NOT** replace `buildScaleSlabLP` with piecewise clipped lower bounds in Phase 5 (all 6 active Phase 5 benchmark ingredients already satisfy `x_j ≥ 0.015 ≫ 0.0005`, so clipping would add complexity without improving any Phase 5 cost).
5. **Affected aspect:** **Completeness/conservatism domain and LP optimality qualification.** Soundness is unaffected.
6. **Disposition & severity:** **`ACCEPT — DOCUMENTATION`** (Immediate: Track C + Track B regressions; **Clipped nonnegative mass-box reformulation deferred to Track D / Phase 6**). **Low–Medium**.
7. **Required remediation:** Update docstrings on `scaleSlabLP_feasible_sound`, `checkScaleSlabOptimal`, and `checkPlantBatch` in `OperationalMargins.lean` stating clearly that: (a) symmetric tolerance relaxation is exact when `x_j ≥ τ_j` for all `j` (and conservative when `0 ≤ x_j < τ_j` with `τ_j > 0`); (b) zero-use optional ingredients require `τ_j = 0`; and (c) LP optimality holds relative to the 24-row shifted LP.
8. **Regression tests & acceptance criteria:** Prove in `Phase5Regressions.lean` that `scaleCert`, `guardCert`, `batch1`, and `batch2` all strictly satisfy `x_j ≥ τ_j` (so conservatism never bites on any published optimum/sheet), prove equality at `x_j = 0, τ_j = 0`, and preserve the `zeroLine` conservatism witness.
9. **Benchmark / theorem impact:** None. All benchmarks and theorem statements stay intact.

---

### P5-04 — CSV Nominal Residual Mass Closure vs. Certificate Binding
1. **Independent reproduction result:** Reproduced in `Phase5Attack.lean:73–78` and `Phase5-Handoff.md` lines 110–113. Modifying `beef_80_20` `residual_nom` from `0.010` to `0.012` creates nominal sum `0.990 + 0.012 = 1.002` yet passes `validate_p5_csv` (which only checked `lo ≤ nom ≤ hi` and `1 - hi ≤ noms_4 ≤ 1 - lo`). `load_slab_ingredients` drops `residual_nom` and keeps `PoR` unchanged. Meanwhile the checked-in CSV already sums to exact `1.000` on every row.
2. **Exact source file and line references:** `data/sausage_ingredients_p5.csv:2–7`; `python/solve_and_emit.py:1278–1302, 1313–1318, 1525–1531`; `ResidualSlab.lean:738–745, 758–764`; `Phase5Witnesses.lean:25–30, 44–51`; `Phase5Attack.lean:73–78`.
3. **Root cause:** `validate_p5_csv` checked `1 - r_hi ≤ sum(4_noms) ≤ 1 - r_lo` rather than exact 5-part nominal closure `sum(4_noms) + r_nom == 1`.
4. **Mathematical or regulatory significance (Deep Scrutiny Ruling):** For synthetic benchmark CSVs (`data/sausage_ingredients_p5.csv`), enforcing exact five-component closure `fat_nom + moisture_nom + protein_nom + salt_nom + residual_nom = 1` prevents silent arithmetic inconsistency in COA tables. Real analytical lab certificates (which measure fat, moisture, protein, and ash independently with analytical error and rounding) do not sum identically to `1` unless a defined "residual-by-difference" or reconciliation convention is used—so the CSV docstring should state both facts explicitly.
5. **Affected aspect:** **Python CSV validation & documentation clarity.** Lean soundness and `checkDesignatedSlabPoR` binding are unaffected (Lean reads only `residual = [lo, hi]` and `noms5`, both verified).
6. **Disposition & severity:** **`ACCEPT — NONBLOCKING`** | **Medium**.
7. **Required remediation (Track A & Track C):** Tighten `validate_p5_csv` to require exact `noms + nom == 1` (`Decimal(1)`) on synthetic Phase 5 CSVs, and note in `validate_p5_csv`'s docstring and CSV notes that real multi-assay lab sheets must either compute residual by difference or carry explicit analytical error models.
8. **Regression tests & acceptance criteria:** Existing checked-in `data/sausage_ingredients_p5.csv` passes untouched; mutating beef `residual_nom` from `0.010` to `0.012` raises `ValueError` in `test_solve_and_emit.py`.
9. **Benchmark / theorem impact:** None.

---

### P5-05 — Empirical Grounding & Sensitivity of Synthetic Residuals, Case C Rescue & C5
1. **Independent reproduction & challenge:**
   - Reproduced `Phase5Attack.lean:80–100, 167–174`: USDA FDC `2514744` rounded averages (`19.4, 62.8, 17.5`) sum to `99.7%` (`0.3%` complement) despite `0.828%` ash; fixed `rescueCert` becomes `.indeterminate` when `beef residual.hi` rises from `1.2%` to `1.3%` (`p_lo = 12.7%`); `c5lot` and `salty` confirm joint attainment of row 13 and row 18 in Case C5.
   - **Independent challenge / extension:** ChatGPT noted fixed `rescueCert` fails at `1.3%` and stopped short of testing re-optimization. Independently sweeping re-optimized `build_slab_robust_lp` proves **Case C rescue remains feasible all the way through `beef residual.hi = 4.0%`** (`1.3%`: `$4.808265/kg`; `2.0%`: `$5.075557/kg`; `3.0%`: `$5.477274/kg`; `4.0%`: `$6.033397/kg`) and only becomes LP-infeasible above `~4.0%–5.0%`. Thus Case C rescue is mathematically robust well beyond any physically plausible beef-trim ash level—though the CSV residual intervals themselves remain **synthetic model assumptions** rather than paired supplier COA lots.
2. **Exact source file and line references:** `data/sausage_ingredients_p5.csv:2–7`; `SPEC.md:137, 147–148`; `Phase5Witnesses.lean:87–126`; `Phase5Attack.lean:80–100, 167–174`.
3. **Root cause:** `data/sausage_ingredients_p5.csv` encodes illustrative USDA-anchored residual bands (`±0.2%` around `1.0%` for beef/pork trim) where `residual` denotes **non-fat, non-moisture, non-protein, non-salt** matter (so total ash and separately added/counted NaCl must not be double-counted).
4. **Mathematical or regulatory significance:** Distinguishes mathematically valid sensitivity from over-claiming supplier occurrence for `widenedC5` (`69.2%` moisture / `8%` protein beef) or paired COA validation.
5. **Affected aspect:** **Physical interpretation & assumption documentation.** Lean soundness and optimality theorems are completely intact.
6. **Disposition & severity:** **`ACCEPT — DOCUMENTATION`** (Empirical paired-COA modeling deferred to **Track D**). **Medium**.
7. **Required remediation (Track C & Track B):** Clarify in `LEAN_TEMPLATE_P5` comments (`solve_and_emit.py` / regenerated `Phase5Witnesses.lean`) that Phase 5 CSV residual intervals are synthetic benchmark assumptions representing non-measured mass complement excluding separately counted salt, and that Case C5 infeasibility is relative to the declared mathematical uncertainty set. Add `Phase5Regressions.lean` tests for `1.3%` fixed-blend sensitivity and C5 attainment (`c5lot`, `salty`).
8. **Regression tests & acceptance criteria:** Verify `evaluateSlab L (slabBlendOf (extra :: widened5.tail) rescueCert.primal) = .indeterminate` (at `r_hi = 13/1000`), `c5lot` row 13 attainment, and `salty` row 18 attainment cleanly without modifying benchmarks.
9. **Benchmark / theorem impact:** Comment-only updates; all theorems and rationals preserved.

---

### P5-06 — Seasoning Target vs. Realized Band, Shrink & "Statutory L" Wording
1. **Independent reproduction & regulatory review:** Reproduced `Phase5Attack.lean:21–25, 52–55, 102–112`. Checked primary sources (`9 CFR 319.180(a)`, `9 CFR 318.22(b)`, `9 CFR 424.21(c)` as documented in `SPEC.md §2, §5, §8`):
   - `lowSpice` (`1.49 kg` seasoning with others fixed) produces realized fraction `149/9999 ≈ 1.4901%` (within `[1.45%, 1.55%]`, below `1.5%` target). Aggregate seasoning mass does not verify active curing nitrite/erythorbate levels (`9 CFR 319.180(a)` / `424.21(c)`).
   - `Phase5Witnesses.lean:185` (and `LEAN_TEMPLATE_P5:1779`) says `"under the statutory L"`, which conflates statutory rules with house specs inside `L = defaultFSISLimits` (`65%` skeletal meat, `12%` protein, salt band, seasoning target) while omitting laboratory determinations (`9 CFR 318.22(b)`), cure/phosphates, and labeling.
   - Replacing `30 g / 100 kg` water shrink with Group 1 protein loss at `Y = 0.92` reduces raw protein from `11.064 kg` to `11.034 kg` (`< 11.04 kg` house floor) and raises FAW by `+5 * 0.0003 / 0.92`, whereas an equal fat-for-water swap leaves FAW invariant.
2. **Exact source file and line references:** `SPEC.md:85, 88, 142, 154`; `OperationalMargins.lean:91–99, 323–335`; `Phase5Witnesses.lean:148–156, 185–194`; `python/solve_and_emit.py:1742–1744, 1779–1781`; `Phase5Attack.lean:21–25, 52–55, 102–112`.
3. **Root cause:** Docstring shorthand `"statutory L"` inside `LEAN_TEMPLATE_P5` omitted house-spec qualification and moisture-only shrink disclaimers already present in `SPEC.md`.
4. **Mathematical or regulatory significance:** Prevents any reader or compliance reviewer from mistaking a Lean certificate over modeled arithmetic limits for full USDA FSIS plant release or non-moisture drip immunity.
5. **Affected aspect:** **Regulatory precision & physical interpretation wording.** Lean soundness is unaffected.
6. **Disposition & severity:** **`ACCEPT — DOCUMENTATION`** (Multi-component drip/solids cook loss deferred to **Track D**). **Medium**.
7. **Required remediation (Track C & Track B):** Update `LEAN_TEMPLATE_P5` comments in `python/solve_and_emit.py` and regenerate `Phase5Witnesses.lean` (zero theorem/constant changes) replacing `"statutory L"` with `"modeled baseline limits L (combining the encoded 9 CFR 319.180 / 318.22 / 424.21 caps and house specs, under moisture-only cook shrink and SPEC.md §5/§8 exclusions)"` and explicitly noting fixed target vs. realized seasoning band and aggregate spice vs. active cure exclusion. Add the two solids-loss sensitivity identities to `Phase5Regressions.lean`.
8. **Regression tests & acceptance criteria:** Generated `Phase5Witnesses.lean` contains zero occurrences of `"the statutory L"`, regenerates byte-identically, and `Phase5Regressions.lean` verifies the two solids-loss sensitivity equations.
9. **Benchmark / theorem impact:** Comment-only updates; all theorems and rationals preserved.

---

### P5-07 — Negative Margins & Invalid Tightened Limits on Generic Entry Points
1. **Independent reproduction result:** Reproduced in `Phase5Attack.lean:114–120, 161–165`. Passing negative margins `relax = ⟨-1/1000, 0, -1/1000, ...⟩` into `evaluatePlantBatch (tightenLimits L relax)` bypasses `checkMarginsNonneg` and verifies the failing `risky` sheet under relaxed limits; conversely `inverted` (`saltLoMargin = 1/100`) and `below` (`fatMargin = 31/100`) pass `checkMarginsNonneg` and are properly rejected as `.invalid` by `evaluatePlantBatch` (because `checkSlabBlendValid` checks `checkLimitsValid`).
2. **Exact source file and line references:** `SPEC.md:141`; `OperationalMargins.lean:37–49, 68–75, 316–336`; `Checker.lean:76–81`; `python/solve_and_emit.py:1436–1441`; `Phase5Attack.lean:114–120, 161–165`.
3. **Root cause:** `tightenLimits` and `evaluatePlantBatch` expose a low-level custom-limit interface without providing a unified guarded entry point that bundles `checkMarginsNonneg`, tightened-limit validity, and batch verification together cleanly.
4. **Mathematical or regulatory significance:** Theorem `tightenLimits_monotone_band` already requires `checkMarginsNonneg m = true`, so no false monotonicity proof is possible; adding a checked guardband API prevents callers from accidentally calling `tightenLimits` with signed relaxation margins or getting no direct statutory soundness lift.
5. **Affected aspect:** **API ergonomics and guardband misuse prevention.** Lean soundness is unaffected.
6. **Disposition & severity:** **`ACCEPT — NONBLOCKING`** | **Low**.
7. **Required remediation (Track B):** Preserve generic `tightenLimits` and `evaluatePlantBatch` for custom limits, add `checkMarginsValid (lim : FSISLimits) (m : MarginSpec) : Bool` (`checkMarginsNonneg m && checkYieldGuard (tightenLimits lim m).cookYield && checkLimitsValid (tightenLimits lim m)`), `evaluateGuardbandedPlantBatch (lim : FSISLimits) (m : MarginSpec) (ings : List SlabIngredientBox) (scale : ScaleSpec) (masses : List Rat) : Verdict`, and `evaluateGuardbandedPlantBatch_verified_sound` (returning `SlabBandCompliant lim scale.seasoningBand` directly via `tightenLimits_monotone_band`) in `OperationalMargins.lean`, plus Python mirrors `margins_valid` and `checked_tighten_limits` in `python/solve_and_emit.py`.
8. **Regression tests & acceptance criteria:** Prove `relax`, `inverted`, and `below` all return `.invalid` under `evaluateGuardbandedPlantBatch` while `batch2` returns `.verified` and lifts cleanly to `L`. Mirror in `python/test_solve_and_emit.py`.
9. **Benchmark / theorem impact:** Strictly additive; preserves all existing theorems and benchmarks.
