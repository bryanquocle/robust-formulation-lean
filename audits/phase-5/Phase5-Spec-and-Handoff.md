# Phase 5 Implementation Handoff for Claude Code

**Date:** 2026-12-14  
**Architect & Auditor:** Gemini  
**Repository Base:** `1a49667` (Phase 4 Closed) + Phase 5 spec-freeze commit on `main`  
**Contract:** `SPEC.md §8` & `data/sausage_ingredients_p5.csv`  
**Constraint:** Core Lean `v4.36.0` only (**zero Mathlib**, **zero `sorry`**, **zero `native_decide` / `ofReduceBool`**, standard axioms `[propext, Classical.choice, Quot.sound]` only). Do **not** push to GitHub.

---

## 1. Architectural Rule: Two-Layer Separation (Multi-Category Ready)

Phase 5 must keep general mathematical theorems strictly separated from USDA cooked-sausage adapters so Phase 6+ food categories (`21 CFR 131.110` dairy, plant-based, nutritional completeness) reuse `SlabCore` without editing sausage modules:

1. **Layer 1 — Category-Agnostic Core (`RobustFormulation/SlabCore.lean`):**
   - Imports **zero** FSIS types (`FSISLimits`, `IngredientBox`, `Comp`, `Blend` must NOT be referenced here).
   - Provides generic `BoxSlab`, constructive non-emptiness `exists_inSlab`, universal exact signed Lagrangian dual `slabUpper` / `slabLower`, generic `MassBox` ratio-clearing linearization `massBox_ratio_le` / `massBox_ratio_ge`, and symmetric scale-tolerance corollaries `symMassBox_ratio_le` / `symMassBox_ratio_ge`.
2. **Layer 2 — FSIS Sausage Adapters:**
   - `RobustFormulation/ResidualSlab.lean`: instantiates `SlabCore` for `SlabIngredientBox` (`data/sausage_ingredients_p5.csv`), defines `RealizesSlab`, `SlabCompliant`, `SlabEndpoints`, 22-row `buildSlabRobustLP`, bidirectional bridge theorems, frozen wrappers (`checkFrozenSlabBenchmark`, `evaluateFrozenSlabBenchmark`), `evaluateSlabWithFarkas` (length guard included from day 1), and `checkSlabPriceOfRobustness` / `checkDesignatedSlabPoR`.
   - `RobustFormulation/OperationalMargins.lean`: defines `MarginSpec`, `tightenLimits` + monotonicity `tightenLimits_monotone`, `ScaleSpec`, `CompliantWithSeasBand`, 24-row `buildScaleSlabLP` + `scaleSlabLP_feasible_sound`, and direct plant-batch verifiers (`checkPlantBatch`, `evaluatePlantBatch`).
   - `RobustFormulation/Phase5Witnesses.lean`: emitted by `python/solve_and_emit.py --emit-phase5`.
   - `RobustFormulation/Phase5Regressions.lean`: permanent positive/negative witnesses and separation/rescue/scale regressions.
   - `RobustFormulation.lean` & `RobustFormulation/AxiomAudit.lean`: import the 5 new modules and audit every exported theorem.

---

## 2. Exact Lean Signatures & Theorem Obligations

### Module 1: `RobustFormulation/SlabCore.lean` (Category-Agnostic)
Define clean list/vector-indexed rational primitives (or parameterize over `n : Nat` / `Vec Rat n`):
- `structure SlabBox (n : Nat) where`
  `lo : Fin n → Rat` (or `List Rat` / `Vec Rat n` consistent with repo style)
  `hi : Fin n → Rat`
  `sumLo : Rat`
  `sumHi : Rat`
- `def SlabBox.InSlab (s : SlabBox n) (c : Fin n → Rat) : Prop := (∀ i, s.lo i ≤ c i ∧ c i ≤ s.hi i) ∧ s.sumLo ≤ ∑ i, c i ∧ ∑ i, c i ≤ s.sumHi`
- `def checkSlabBoxValid` (boolean check equivalent to `(∀ i, s.lo i ≤ s.hi i) ∧ s.sumLo ≤ s.sumHi ∧ ∑ s.lo ≤ s.sumHi ∧ ∑ s.hi ≥ s.sumLo`) and theorem:
  - `checkSlabBoxValid_sound : checkSlabBoxValid s = true → ...`
  - **Constructive non-emptiness theorem:** `exists_inSlab : valid s → ∃ c, s.InSlab c` (construct the explicit convex-combination point between `lo` and `hi`—or piecewise fill—proving the slab is never vacuous when `checkSlabBoxValid s = true`).
- **Universal signed dual:**
  - `boxUpper (k s) := ∑ i, if k i ≥ 0 then k i * s.hi i else k i * s.lo i`
  - `slabUpper (k) (s) := min over λ ∈ (0 :: list k) of ((if λ ≥ 0 then λ * s.sumHi else λ * s.sumLo) + boxUpper (fun i => k i - λ) s)`
  - `slabLower (k) (s) := -slabUpper (fun i => -k i) s`
  - Required theorems (zero coefficient restrictions!):
    - `eval_le_slabUpper : s.InSlab c → ∑ i, k i * c i ≤ slabUpper k s`
    - `slabLower_le_eval : s.InSlab c → slabLower k s ≤ ∑ i, k i * c i`
- **Linear ratio-clearing (`MassBox`):**
  - `InMassBox lo hi m := (∀ j, lo j ≤ m j ∧ m j ≤ hi j) ∧ 0 < ∑ j, m j`
  - `massBox_ratio_le`: if `∑ j, (if a j - rhs ≥ 0 then (a j - rhs) * hi j else (a j - rhs) * lo j) ≤ 0`, then `∀ m` in `MassBox`, `(∑ j, a j * m j) / (∑ j, m j) ≤ rhs`.
  - `massBox_ratio_ge`: dual lower-bound theorem (`(∑ j, a j * m j) / (∑ j, m j) ≥ rhs`).
  - `symMassBox_ratio_le` / `symMassBox_ratio_ge`: specialization to `lo j = x j - τ j`, `hi j = x j + τ j` under `0 ≤ τ j ≤ x j`, `∑ x j = 1`, `∑ τ j < 1`, showing `∑ a j * x j + ∑ |a j - rhs| * τ j ≤ rhs` (or `≥ rhs + shift`) implies the ratio inequality for every `m` with `|m j - x j| ≤ τ j`.

### Module 2: `RobustFormulation/ResidualSlab.lean` (FSIS Two-Sided Slab Adapter)
- `structure SlabIngredientBox where` (`ing : IngredientBox`, `residual : Interval`)
- `def SlabIngredientBox.toSlabBox` (`L = 1 - residual.hi`, `U = 1 - residual.lo`)
- `checkSlabLineValid` (checks `checkCoupledLineValid`, `0 ≤ residual.lo ≤ residual.hi ≤ 1`, and `checkSlabBoxValid`), `checkSlabBlendValid`, `RealizesSlab`, `SlabCompliant`
- `SlabEndpoints`, `slabRobust : checkSlabBlendValid b = true → SlabEndpoints lim b → SlabCompliant lim b`
- `checkSlabRobust`, `evaluateSlab`, `evaluateSlabWithFarkas` (must check `xs.length != ings.length → .invalid` BEFORE `blendOf`, with `evaluateSlabWithFarkas_length_mismatch` and `evaluateSlabWithFarkas_length`)
- `checkFrozenSlabBenchmark`, `evaluateFrozenSlabBenchmark` + `_sound` / `_verified_sound`
- `buildSlabRobustLP` (canonical 22-row LP) + `slabRobustLP_feasible_endpoints`, `slabRobustLP_of_endpoints`, `slabRobustLP_farkas_sound`, `checkSlabRobustOptimal`, `checkSlabPriceOfRobustness` (also requiring nominal `c` inside `[1 - r.hi, 1 - r.lo]`).

### Module 3: `RobustFormulation/OperationalMargins.lean` (Margins + Weighing + Plant Batch)
- `structure MarginSpec where` (`fatMargin`, `fawMargin`, `proteinMargin`, `saltLoMargin`, `saltHiMargin`, `yieldLoMargin`, `yieldHiMargin : Rat`)
- `def defaultMargins : MarginSpec` (`25/10000`, `25/10000`, `25/10000`, `0`, `0`, `5/1000`, `5/1000`)
- `def checkMarginsNonneg (m : MarginSpec) : Bool` and `def tightenLimits (lim : FSISLimits) (m : MarginSpec) : FSISLimits`
- `theorem tightenLimits_monotone` (`SlabCompliant (tightenLimits lim m) b → SlabCompliant lim b`, assuming `checkMarginsNonneg m = true` and tightened yield valid `0 < y_lo ≤ y_hi ≤ 1`)
- `structure ScaleSpec where` (`batchMassKg : Rat`, `taus : List Rat`, `seasoningBand : Rat`)
- `def defaultScale : ScaleSpec` (`100`, `[5/10000, 5/10000, 5/10000, 1/10000, 1/10000, 1/10000]`, `5/10000`)
- `def CompliantWithSeasBand (lim : FSISLimits) (band : Rat) ...` (enforces statutory `lim` plus realized seasoning in `[lim.seasoningTarget - band, lim.seasoningTarget + band]` after scale renormalization)
- `def buildScaleSlabLP (lim : FSISLimits) (ings : List SlabIngredientBox) (taus : List Rat) (seasBand : Rat) : LP` (canonical 24-row LP: 22 shifted FSIS/target rows + 2 realized seasoning band rows)
- `theorem scaleSlabLP_feasible_sound` (via `symMassBox_ratio_le` / `_ge`: any feasible target vector `x` with `x_j ≥ τ_j` stays `CompliantWithSeasBand lim band` across *every* COA realization in the slab, *every* yield in `lim.cookYield`, AND *every* scale weighing `m_j ∈ [batch * (x_j - τ_j), batch * (x_j + τ_j)]`)
- `def checkPlantBatch` / `def evaluatePlantBatch` (rejects `massesKg.length != ings.length` with `.invalid`; directly verifies a physical `kg` batch sheet `[40.9, 32.6, ...]` against `SlabCore`'s `MassBox` theorem without requiring equality constraints on rounded batch sum if tolerances allow, or normalizing on exact sum = `100` kg).

---

## 3. Preserved & Target Verified Benchmarks (Exact Rational USD/kg Raw, `ε = 0`)

### Preserved v1 & Phase 4 Numbers (Must Stay Identical)
- Nominal optimum: `25014841/8125000` (`$3.078750`)
- v1 Independent Box: `75400032293/20200000000` (`$3.732675`)
- Phase 4 Coupled: `2319860921/650000000` (`$3.569017`)
- Phase 4 Coupled PoR: `24513357/50000000` (`$0.490267`)
- Phase 4 Box Savings: `1719064309/10504000000` (`$0.163658`)

### New Phase 5 Verified Targets (`data/sausage_ingredients_p5.csv`, `Y ∈ [0.88, 0.92]`)
1. **Phase 5a Slab Optimum (`defaultFSISLimits`):** `230823137157/64675000000` (`$3.568970`)
2. **Case C Rescue (`Witnesses.widened` + Phase 5 residual slab):** `15195533967/3184000000` (`$4.772467`)
3. **Case C5 True Slab Infeasibility (`Witnesses.widened` with `beef` `w_hi = 72/100`):** `.infeasible` via kernel-checked Farkas ray
4. **Phase 5b-1 Scale-Tolerance Continuous Optimum (`defaultFSISLimits` + `defaultScale`):** `144772158772843/40421875000000` (`$3.581530`)
5. **Phase 5b-1 `0.1 kg`-Grid `100 kg` Batch:** `[409/1000, 326/1000, 217/1000, 17/1000, 16/1000, 15/1000]` = `359947/100000` (`$3.599470`)
6. **Phase 5b-2 Guardbanded + Scale-Tolerance Continuous Optimum (`defaultMargins` + `defaultScale`):** `192181516224677/51740000000000` (`$3.714370`)
7. **Phase 5b-2 `0.1 kg`-Grid `100 kg` Guardbanded Batch:** `[438/1000, 307/1000, 207/1000, 17/1000, 16/1000, 15/1000]` = `372977/100000` (`$3.729770`)

Emit these in `RobustFormulation/Phase5Witnesses.lean` via `python python/solve_and_emit.py --emit-phase5 RobustFormulation/Phase5Witnesses.lean`, including `checkDesignatedSlabPoR` and `slabA_designated_por_certified` (binding `defaultFSISLimits`, `p5` ingredients/nominals, `yNom = 9/10`, `ε = 0`).

---

## 4. Required Regressions (`RobustFormulation/Phase5Regressions.lean`)

Include positive and negative kernel-checked regressions for:
1. **`SlabCore` Non-Emptiness Reject:** An empty slab (`∑ hi < 1 - r.hi`, e.g. `beef` with `r = [0.00, 0.01]` and artificially lowered `moisture.hi = 0.55` so max sum `0.95 < 0.99`) returns `.invalid` from `evaluateFrozenSlabBenchmark`.
2. **`P4-06` Universal Exactness:** Re-evaluate Phase 4's `salty` example (`moisture = [1/10, 1/10]`, `salt = [0, 1]`, `r = [0, 1]`, `k = ⟨0, 0, 0, 2⟩`) under `slabUpper` and prove it equals `9/5` directly (`1/10` gap eliminated).
3. **Phase 5a vs Phase 4 Separation:** `slabBlend` (`230823137157/64675000000`) returns `.verified` on `evaluateFrozenSlabBenchmark` and `.indeterminate` on `evaluateFrozenCoupledBenchmark` (failing Row 13 only).
4. **Case C Rescue & Case C5 True Infeasibility:** `Witnesses.widened` + P5 residuals is `.verified` under `evaluateFrozenSlabBenchmark`; widening `beef.moisture.hi` to `72/100` yields `.infeasible` with verified Farkas ray via `evaluateSlabWithFarkas`.
5. **Length-Mismatch Guard:** `evaluateSlabWithFarkas` and `evaluatePlantBatch` return `.invalid` on both 7-element and 5-element lists, even with a valid Case C5 Farkas ray.
6. **Margins & Plant-Scale Batch Certification:**
   - Un-guardbanded Phase 5a optimum fails `evaluateFrozenSlabBenchmark (tightenLimits defaultFSISLimits defaultMargins)` and fails scale-tolerance check.
   - Both `100 kg` `0.1 kg`-rounded batch sheets (`[40.9, 32.6, 21.7, 1.7, 1.6, 1.5]` under `defaultFSISLimits` and `[43.8, 30.7, 20.7, 1.7, 1.6, 1.5]` under `tightenLimits defaultFSISLimits defaultMargins`) are `.verified` under `evaluatePlantBatch` for full `±50 g` / `±10 g` scale error!
   - An explicit adversarial scale perturbation outside tolerance (or an adversarial `+60 g` error on beef) is demonstrated to fail `Compliant` or exit the `MassBox`.

---

## 5. File Governance

### Files Claude May Create / Modify
- Create: `RobustFormulation/SlabCore.lean`
- Create: `RobustFormulation/ResidualSlab.lean`
- Create: `RobustFormulation/OperationalMargins.lean`
- Create: `RobustFormulation/Phase5Witnesses.lean` (via `solve_and_emit.py --emit-phase5`)
- Create: `RobustFormulation/Phase5Regressions.lean`
- Modify: `RobustFormulation.lean`, `RobustFormulation/AxiomAudit.lean`
- Modify: `python/solve_and_emit.py`, `python/test_solve_and_emit.py`
- Modify (closeout only): `STATE.md`, `DECISIONS.md`

### Files Claude Must Preserve Untouched
- **Frozen v1:** `Types.lean`, `BoxRobust.lean`, `Certificates.lean`, `Checker.lean`, `RobustLP.lean`, `Witnesses.lean`, `Phase2Regressions.lean`, `Phase3Regressions.lean`
- **Frozen Phase 4:** `CoupledSimplex.lean`, `Phase4Witnesses.lean`, `Phase4Regressions.lean`
- **Frozen Specs & Data:** `SPEC.md`, `data/sausage_ingredients.csv`, `data/sausage_ingredients_p5.csv`
- **Frozen Audits:** `audits/phase-2/`, `audits/phase-3/`, `audits/phase-4/`, and `audits/phase-5/Phase5-Spec-and-Handoff.md`

---

## 6. Verification Commands & Definition of Done

Run in conda-activated environment (`C:\Users\bryan\anaconda3\python.exe`, Lean `v4.36.0`):
1. `lake build` (0 errors, 0 warnings, 0 `sorry`, 0 `native_decide` / `ofReduceBool`)
2. `lake env lean RobustFormulation/AxiomAudit.lean` (every theorem—including all new Phase 5 definitions/theorems—standard axioms only, zero `sorryAx`)
3. `python -m unittest python/test_solve_and_emit.py` (0 failures, 0 skips on SciPy; test CSV loader for `sausage_ingredients_p5.csv`, all 7 Phase 5 exact rationals, plant batch rounding & scale tolerance checks, and byte-identical regeneration across `Witnesses.lean`, `Phase4Witnesses.lean`, AND `Phase5Witnesses.lean`)
4. Confirm `git diff 1a49667..HEAD` is empty across all frozen v1 modules, all frozen Phase 4 modules, `data/sausage_ingredients.csv`, `audits/phase-2/`, `audits/phase-3/`, and `audits/phase-4/`.
5. Update `STATE.md` (< 60 lines) and `DECISIONS.md`, commit cleanly on local `main` (do **not** push), and report exact commit hashes and verification output for Gemini audit.
