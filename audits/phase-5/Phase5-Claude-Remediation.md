# Phase 5 Gate 3 — Claude Code Remediation Handoff

**Date:** 2026-12-14
**Adjudicator:** Gemini (`audits/phase-5/Phase5-Gemini-Adjudication.md`)
**Base Commit:** `f26fd60` (`f26fd60da03b513c2b2fa90d956e800cd864e951`, on top of `4c6ea81`)
**Status:** Phase 5 remains **OPEN** pending **Track A (`P5-01` [BLOCKING], `P5-04`)**, **Track B (`P5-02`, `P5-07`, regressions)**, and **Track C (documentation/comment precision)**. **Track D is DEFERRED** outside Phase 5.

---

## 1. Prioritized Execution Sequence

1. **Track A — Required Correctness & Validation Fixes (`P5-01` [BLOCKING], `P5-04`)**
2. **Track B — API Hardening & Regression Coverage (`P5-02`, `P5-07`, plus `P5-03`/`P5-05`/`P5-06` regressions)**
3. **Track C — Documentation & Claim Corrections (`P5-03`, `P5-05`, `P5-06`)**
4. **Regenerate Witnesses (`--emit-phase5`), Audit Axioms, Run Full Verification Suite, Commit (Local Only)**

> Do **not** implement Track D (clipped nonnegative mass-box LP reformulation, paired same-basis supplier COA datasets, or non-moisture drip/solids cook loss).

---

## 2. Exact Work Items Mapped by Track & Finding ID

### Track A — Required Correctness & Validation Fixes

#### Task A1 [`P5-01` — BLOCKING]: Python Preflight Validation Parity (`python/solve_and_emit.py`)
Close every validation gap between Python and Lean ([OperationalMargins.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/OperationalMargins.lean), [ResidualSlab.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/ResidualSlab.lean)):
1. Add exact Python mirrors of Lean's limit, duplicate, scale, and plant-input checks:
   - `limits_valid(lim: Limits) -> bool`: exact mirror of `checkYieldGuard` + `checkLimitsValid`:
     `0 < lim.y_lo <= lim.y_hi <= 1`, all fraction bounds (`max_fat`, `max_fat_plus_aw`, `min_protein`, `min_salt`, `max_salt`, `seasoning_target`, `max_spi`, `group2_allowance`, `min_skeletal_meat`, `max_poultry_excl_water`) in `[0, 1]`, and `lim.min_salt <= lim.max_salt`.
   - `slab_duplicates_consistent(ings: list[SlabIngredient]) -> bool`: exact mirror of `checkSlabDuplicatesConsistent` (same `name` $\implies$ identical `role`, `group`, `fat`, `moisture`, `protein`, `salt`, `cost`, and `residual`; splits with matching metadata remain allowed).
   - `scale_valid(ings: list[SlabIngredient], taus, band: Fraction, batch: Fraction) -> bool`:
     `len(taus) == len(ings)`, `batch > 0`, `all(Fraction(t) >= 0 for t in taus)`, `sum(Fraction(t) for t in taus) < 1`, `Fraction(band) >= 0`.
   - `plant_inputs_valid(lim: Limits, ings: list[SlabIngredient], masses, taus, band, batch) -> bool`:
     `len(masses) == len(ings)`, `limits_valid(lim)`, `all(slab_line_valid(s) for s in ings)`, `slab_duplicates_consistent(ings)`, `scale_valid(ings, taus, band, batch)`, `all(Fraction(m) >= 0 for m in masses)`, `sum(Fraction(m) for m in masses) == Fraction(batch)`, and `sum(Fraction(m) - Fraction(batch) * Fraction(t) for m, t in zip(masses, taus)) > 0`.
2. Enforce strict validation at all three Python entry points:
   - `build_scale_slab_lp(lim, ings, taus, band)`: validate `limits_valid(lim)`, `all(slab_line_valid(s) for s in ings)`, `slab_duplicates_consistent(ings)`, `len(taus) == len(ings)`, `all(Fraction(t) >= 0 for t in taus)`, `sum(Fraction(t) for t in taus) < 1`, `Fraction(band) >= 0`; **raise `ValueError`** on any mismatch (explicitly preventing silent `zip` truncation on both short `[]` AND over-long `taus + [999]`).
   - `plant_batch_failures(lim, ings, masses, taus=None, band=DEFAULT_BAND, batch=DEFAULT_BATCH_KG)`: call `plant_inputs_valid(...)` first and **raise `ValueError`** on malformed inputs (no silent `zip` truncation or inverted weighing intervals).
   - `check_plant_batch(lim, ings, masses, taus=None, band=DEFAULT_BAND, batch=DEFAULT_BATCH_KG) -> bool`: return `False` immediately whenever `not plant_inputs_valid(...)` before checking seasoning target or `plant_batch_failures`.

#### Task A2 [`P5-04` — NONBLOCKING]: Exact Synthetic Nominal Closure (`python/solve_and_emit.py`)
- Tighten `validate_p5_csv(csv_path)` (around line 1294) to enforce **exact five-part nominal closure** on every row:
  `noms + nom == 1` (i.e., `fat_nom + moisture_nom + protein_nom + salt_nom + residual_nom == Decimal(1)`), while keeping `0 <= r_min <= r_nom <= r_max <= 1` and `mins <= 1 - r_min` / `maxs >= 1 - r_max`.
- Update `validate_p5_csv`'s docstring to note that exact closure applies to the synthetic benchmark CSV contract, whereas independent multi-assay lab sheets must define a residual-by-difference or analytical-error convention.

---

### Track B — API Hardening & Regression Coverage

#### Task B1 [`P5-02`]: Designated Plant Batch Sheet & `0.1 kg` Grid Check (`OperationalMargins.lean`)
Keep generic `checkPlantBatch` and `evaluatePlantBatch` unchanged in signature and fractional semantics. Add additive designated wrappers:
- `def checkOnGrid (gridDen : Nat) (masses : List Rat) : Bool := masses.all (fun m => decide ((m * gridDen).den = 1))`
- `def designatedScale : ScaleSpec := defaultScale` (with explicit theorem `designatedScale_eq : designatedScale = defaultScale := rfl` and ordered tolerances `[5/10000, 5/10000, 5/10000, 1/10000, 1/10000, 1/10000]` on `batchMassKg = 100`, i.e. `50 g` majors / `10 g` minors).
- `def checkDesignatedPlantSheet (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec) (masses : List Rat) : Bool`:
  requires `scale = defaultScale` (`decide (scale.batchMassKg = 100 && scale.taus = defaultScale.taus && scale.seasoningBand = 5/10000)`), `ings.length = 6`, `checkOnGrid 10 masses`, and `checkPlantBatch lim ings scale masses`.
- `def evaluateDesignatedPlantSheet (lim : FSISLimits) (ings : List SlabIngredientBox) (scale : ScaleSpec) (masses : List Rat) : Verdict`:
  returns `.invalid` if `!checkPlantInputsValid lim ings scale masses || !checkOnGrid 10 masses || !(decide (scale.batchMassKg = 100) && decide (scale.taus = defaultScale.taus) && decide (scale.seasoningBand = 5/10000))`; else `.verified` if `checkDesignatedPlantSheet lim ings scale masses` else `.indeterminate`.
- Prove `checkDesignatedPlantSheet_sound` and `evaluateDesignatedPlantSheet_verified_sound` lifting cleanly to `SlabBandCompliant`.

#### Task B2 [`P5-07`]: Checked Guardband Entry Points (`OperationalMargins.lean` & `python/solve_and_emit.py`)
Keep generic `tightenLimits` and `evaluatePlantBatch` untouched for custom limit evaluation. Add:
- In `OperationalMargins.lean`:
  - `def checkMarginsValid (lim : FSISLimits) (m : MarginSpec) : Bool :=`
    `checkMarginsNonneg m && checkYieldGuard (tightenLimits lim m).cookYield && checkLimitsValid (tightenLimits lim m)`
  - `def evaluateGuardbandedPlantBatch (lim : FSISLimits) (m : MarginSpec) (ings : List SlabIngredientBox) (scale : ScaleSpec) (masses : List Rat) : Verdict :=`
    `if checkMarginsValid lim m = false then .invalid else evaluatePlantBatch (tightenLimits lim m) ings scale masses`
  - Prove `evaluateGuardbandedPlantBatch_verified_sound`:
    `evaluateGuardbandedPlantBatch lim m ings scale masses = .verified → ∀ μ ∈ box, SlabBandCompliant lim scale.seasoningBand ...` (lifting directly back to `lim` via `tightenLimits_monotone_band`, not just `tightenLimits lim m`!).
- In `python/solve_and_emit.py`:
  - Add `margins_valid(lim: Limits, m: Margins) -> bool` and `checked_tighten_limits(lim: Limits, m: Margins) -> Limits` (raising `ValueError` if negative margins or invalid tightened limits) and use `checked_tighten_limits` inside `run_pipeline_phase5`.

#### Task B3 [All Findings]: Lean Regressions (`RobustFormulation/Phase5Regressions.lean` & `AxiomAudit.lean`)
Add a dedicated namespace `RobustFormulation.Phase5Gate3` (zero `sorry`, `decide +kernel` for computational checks, registered in `AxiomAudit.lean`) proving:
1. **`P5-01` parity & risky sheet:**
   - `risky := [408/10, 327/10, 217/10, 17/10, 8/5, 3/2]`: `evaluatePlantBatch L ings5 defaultScale risky = .indeterminate`, and in-tolerance `weighed` exceeds `L.maxFat` (`527851/1758592 > 3/10`).
   - Duplicate beef with mismatched residual (`clash`) + `evaluatePlantBatch L clash seven (batch1 ++ [0]) = .invalid`.
2. **`P5-02` designated scale/grid regressions:**
   - `evaluateDesignatedPlantSheet L ings5 defaultScale batch1 = .verified` and `evaluateDesignatedPlantSheet Lg ings5 defaultScale batch2 = .verified`.
   - `10 kg` scaled sheet (`small` with `ten`) passes generic `evaluatePlantBatch` (`.verified`) and **fails** `evaluateDesignatedPlantSheet` (`.invalid`).
   - `10 kg` with preserved `50 g`/`10 g` absolute errors (`device`) returns `.indeterminate`.
   - Swapped major/minor tolerances (`[1/10000, 1/10000, 1/10000, 5/10000, 5/10000, 5/10000]`) rejected by `evaluateDesignatedPlantSheet` (`.invalid`).
   - Off-grid `fine` (`[40901/1000, 32599/1000, ...]`) passes generic `evaluatePlantBatch` (`.verified`) and returns `.invalid` on `evaluateDesignatedPlantSheet`.
3. **`P5-03` weighing domain regressions:**
   - All 6 entries of `scaleCert.primal`, `guardCert.primal`, `batch1 / 100`, and `batch2 / 100` satisfy `x_j ≥ τ_j` (`defaultScale.taus`).
   - Zero-use with zero tolerance (`τ = 0`) achieves exact bound without conservatism (`evaluatePlantBatch L (ings5 ++ [beef]) (defaultScale with taus ++ [0]) (batch1 ++ [0]) = .verified`).
   - Conservatism witness (`zeroLine` returns `.indeterminate` even though `[0, 0.6]` on row 15 passes via `halfLine`).
4. **`P5-05` sensitivity & C5 attainment regressions:**
   - Raising `widened5[0].residual.hi` from `12/1000` to `13/1000` turns fixed `rescueCert.primal` `.indeterminate` under `evaluateSlab L` while keeping re-optimization open to `SPEC`/research notes.
   - `c5lot` satisfies `checkNominalSlabInBox widenedC5 c5lot = true` and attains `(branch2K _).eval = slabUpper` on all 6 lines; `salty` attains `(saltK _).eval = slabUpper` on all 6 lines.
5. **`P5-06` solids-loss sensitivity regressions:**
   - Equal `30 g / 100 kg` fat-for-water swap at `Y = 0.92` leaves FAW unchanged (`combo (3/10000) 0 = combo 0 0`).
   - Equal `30 g / 100 kg` Group 1 protein-for-water swap drops protein below `L.minProtein` and raises FAW by `5 * (3/10000) / (23/25)`.
6. **`P5-07` checked guardband regressions:**
   - `evaluateGuardbandedPlantBatch L defaultMargins ings5 defaultScale batch2 = .verified`.
   - Signed relaxation `relax := ⟨-1/1000, 0, -1/1000, 0, 0, 0, 0⟩`, `inverted` (`saltLoMargin = 1/100`), and `below` (`fatMargin = 31/100`) all return **`.invalid`** under `evaluateGuardbandedPlantBatch`.

#### Task B4 [All Python Fixes]: Unit Tests (`python/test_solve_and_emit.py`)
Add tests verifying:
- `P5-01` failures & rejections: `plant_batch_failures(L, I, risky) == [8, 15]`; `check_plant_batch(L, I, risky) == False`; `check_plant_batch` returns `False` on `batch=1`, negated `taus`, Case D slurry with `[-1]*6`, duplicate beef with conflicting residual, negative `band`, invalid `lim`; `plant_batch_failures` and `build_scale_slab_lp` raise `ValueError` on short (`[]`), long (`T + [999]`), negative `taus`, negative `band`, invalid `lim`, or duplicate inconsistent `ings`.
- `P5-04` exact nominal closure: mutating `beef` `residual_nom` to `0.012` fails `validate_p5_csv` (`ValueError`), while checked-in `data/sausage_ingredients_p5.csv` still passes.
- `P5-05` re-optimization sensitivity test: `beef residual.hi = 0.013` fixed `rescueCert` fails while re-optimized `rescue` succeeds at `Fraction(60759638407, 12636500000)`.
- `P5-07` `checked_tighten_limits`: rejects negative margins and invalid tightened limits (`ValueError`).
- Byte-identical regeneration of `Witnesses.lean`, `Phase4Witnesses.lean`, and `Phase5Witnesses.lean` (after Track C comment update).

---

### Track C — Documentation & Claim Corrections (`P5-03`, `P5-05`, `P5-06`)

1. **`OperationalMargins.lean` docstrings (`P5-03`, `P5-06`):**
   - Document on `scaleSlabLP_feasible_sound`, `checkScaleSlabOptimal`, and `checkPlantBatch` that:
     (i) `[x_j - τ_j, x_j + τ_j]` is exact when `x_j ≥ τ_j` for all `j` and conservatively sufficient when `0 ≤ x_j < τ_j` (`τ_j > 0`); zero-use ingredients should set `τ_j = 0`; LP optimality applies over the shifted 24-row LP;
     (ii) `tightenLimits_monotone` / `Compliant` enforce the modeled baseline `FSISLimits` (statutory `9 CFR 319.180` / `318.22` / `424.21` limits combined with house specifications, under moisture-only cook shrink and `SPEC.md §5/§8` exclusions).
2. **`LEAN_TEMPLATE_P5` comment-only fix (`python/solve_and_emit.py:1600–1791`) -> regenerate `Phase5Witnesses.lean` (`P5-05`, `P5-06`):**
   - Preserve every theorem name, type, proof, and benchmark rational **unchanged**.
   - Update generated comments to:
     - Replace `"the statutory L"` (`1779`) with `"the modeled baseline limits L (encoded 9 CFR 319.180 / 318.22 / 424.21 limits plus house specs, under moisture-only cook shrink and SPEC.md §5/§8 exclusions)"`.
     - Note alongside `batch1_sound` / `batch2_statutory_sound` and header comments: (a) target seasoning is fixed at `1.5%` while realized batch seasoning spans `[1.45%, 1.55%]` and aggregate spice mass does not certify active curing agents; (b) `data/sausage_ingredients_p5.csv` residual bands are synthetic benchmark assumptions representing non-measured mass complement excluding separately counted NaCl (Case C5 is a declared uncertainty stress case, not a validated supplier claim).

---

### Track D — Deferred Mathematical / Physical-Model Research (OUT OF SCOPE NOW)
- Clipped nonnegative mass-box LP reformulation (`m_j ∈ [max(0, x_j - τ_j), x_j + τ_j]`) when `x_j < τ_j` (`P5-03`).
- Paired same-basis supplier COA sampling and empirical ash/NaCl accounting (`P5-05`).
- Multi-component fat/protein drip and solids cook-loss modeling (`P5-06`).

---

## 3. Preserved Invariants & File Boundaries

### Exact Benchmark Invariants (Must Not Change)
- v1 / Phase 4: Nominal `25014841/8125000`, v1 Box `75400032293/20200000000`, P4 Coupled `2319860921/650000000`, P4 PoR `24513357/50000000`, Box Savings `1719064309/10504000000`.
- Phase 5: 5a Slab `230823137157/64675000000`, Slab PoR `2438846369/4975000000`, Case C Rescue `15195533967/3184000000`, 5b-1 Continuous `144772158772843/40421875000000`, 5b-1 Sheet `359947/100000`, 5b-2 Continuous `192181516224677/51740000000000`, 5b-2 Sheet `372977/100000`.

### Allowed Files vs. Strictly Preserved Files
- **May Modify:** `RobustFormulation/OperationalMargins.lean`, `RobustFormulation/Phase5Witnesses.lean` (via `--emit-phase5`, comment-only change), `RobustFormulation/Phase5Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `STATE.md`, `DECISIONS.md`.
- **Must Preserve Untouched:** `SlabCore.lean`, `ResidualSlab.lean`, all frozen v1 & Phase 4 Lean modules, `SPEC.md`, `data/*.csv`, `audits/phase-2/`, `audits/phase-3/`, `audits/phase-4/`, `audits/phase-5/Phase5-Spec-and-Handoff.md`, `audits/phase-5/Phase5-Handoff.md`, `audits/phase-5/Phase5Attack.lean`, `audits/phase-5/Phase5-Gemini-Adjudication.md`, `audits/phase-5/Phase5-Claude-Remediation.md`.

---

## 4. Verification Commands & Completion Criteria

Run in conda-activated environment (`C:\Users\bryan\anaconda3\python.exe`, Lean `v4.36.0`):
1. `lake build` → exit `0`, `0` warnings/errors, zero `sorry` / `admit` / `native_decide` / `ofReduceBool`.
2. `lake env lean RobustFormulation/AxiomAudit.lean` → exit `0`, standard axioms only, zero `sorryAx`.
3. `lake env lean audits/phase-5/Phase5Attack.lean` → still compiles cleanly (exit `0`; historical attack witnesses are unchanged and Lean's generic checks preserve intended behavior).
4. `python -m unittest python/test_solve_and_emit.py` → `0` failures, `0` skips on SciPy, including byte-identical regeneration of `Witnesses.lean`, `Phase4Witnesses.lean`, and `Phase5Witnesses.lean`.
5. **Re-run Python replay from `Phase5-Handoff.md` lines 88–114:** Confirm `P5-01` and `P5-04` exploit assertions **now FAIL** (`check_plant_batch` returns `False` on `batch=1`, negative `taus`, slurry, duplicate clash; `build_scale_slab_lp([])` and `validate_p5_csv` with `residual_nom = 0.012` raise `ValueError`).
6. Confirm empty `git diff f26fd60..HEAD` on `SlabCore.lean`, `ResidualSlab.lean`, `SPEC.md`, `data/`, `audits/`, and empty `git diff 1a49667..HEAD` on all frozen v1/Phase 4 modules.
7. Update `STATE.md` (< 60 lines) and `DECISIONS.md`, commit cleanly on local `main` (**do not push**), and report commit hashes and full outputs for Gemini closeout audit.
