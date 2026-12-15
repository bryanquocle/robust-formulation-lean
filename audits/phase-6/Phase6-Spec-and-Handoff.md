# Phase 6 Implementation Handoff for Claude Code

**Date:** 2026-12-14
**Architect & Auditor:** Gemini
**Repository Base:** `7c23dd5` (Phases 1–5 Closed) + Phase 6 spec-freeze commit on local `main`
**Contract:** `SPEC.md §9` & `data/dairy_streams.csv`
**Regulatory Anchor:** `21 CFR 131.110` (Milk — `≥ 3.25%` milkfat, `≥ 8.25%` milk solids not fat, permitted standardization streams)
**Constraint:** Core Lean `v4.36.0` only (**zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide` / `ofReduceBool`**, standard axioms `[propext, Classical.choice, Quot.sound]` only). Do **not** push to GitHub.

---

## 1. Non-Negotiable Architectural Proof Rule

Phase 6 exists to prove mechanically that `SlabCore.lean` + `Certificates.lean` + `Checker.lean` are genuinely **category-agnostic**:
- `RobustFormulation/DairyStandardization.lean` must import **ONLY** `RobustFormulation.SlabCore` and `RobustFormulation.Checker` (no imports of `BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, or any `Witnesses` / `FSISLimits` types; `IngredientBox` / `FSISLimits` must not appear anywhere in `DairyStandardization.lean`).
- **Zero edits** to `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, or any Phase 1–5 module or dataset.

---

## 2. Exact Lean Module & Theorem Obligations

### Module 1: `RobustFormulation/DairyStandardization.lean`
1. **Domain Types:**
   - `inductive DairyRole | rawMilk | skimMilk | cream | condensedSkim | dryWholeMilk | nfdm | addedWater deriving Repr, DecidableEq, BEq`
   - `structure DairyStream where` (`name : String`, `role : DairyRole`, `fat : Interval`, `msnf : Interval`, `water : Interval`, `costPerKg : Rat`) `deriving Repr, DecidableEq`
   - `structure DairyComp where` (`fat : Rat`, `msnf : Rat`, `water : Rat`) `deriving Repr, DecidableEq`
   - `structure DairyLimits where` (`minFat`, `maxFat`, `minMSNF`, `minTotalSolids`, `maxTotalSolids`, `minRawMilk`, `maxNFDM : Rat`) `deriving Repr`
   - `def defaultDairyLimits : DairyLimits := { minFat := 13/400, maxFat := 3/80, minMSNF := 33/400, minTotalSolids := 3/25, maxTotalSolids := 129/1000, minRawMilk := 1/2, maxNFDM := 3/100 }`
     *(Docstring must separate `21 CFR 131.110(a)` statutory floors `minFat`/`minMSNF` and `addedWater = 0` from house specs `maxFat`, `minTotalSolids`, `maxTotalSolids`, `minRawMilk`, `maxNFDM`, and state exclusions: pasteurization `131.110(a)`, vitamins A/D `131.110(b)`, characterizing flavorings `131.110(c)`, AOAC testing `131.110(d)`, labeling `131.110(e)`.)*
   - `abbrev DairyBlend := List (DairyStream × Rat)`

2. **3-Component Equality Slab via `SlabCore` (`sumLo = 1, sumHi = 1`):**
   - `DairyStream.toSlabBox` builds `SlabBox 3` (`[fat, msnf, water]`, `sumLo = 1`, `sumHi = 1`).
   - `DairyComp.InDairySlab s` (`c.fat ∈ fat ∧ c.msnf ∈ msnf ∧ c.water ∈ water ∧ c.fat + c.msnf + c.water = 1`) and `RealizesDairy b r`.
   - `DairyLinCoeff` (`f`, `m`, `w : Rat`), `dSlabUpper`, `dSlabLower` delegated directly to `SlabCore.slabUpper 3` / `slabLower 3` with `dEval_le_slabUpper` and `dSlabLower_le_eval`.
   - Also provide `dBoxUpper` / `dBoxLower` (delegating to `SlabCore.boxUpper 3`) for independent-box comparison (`buildDairyBoxLP`, `checkDairyBoxRobust`, `evaluateDairyBox`).

3. **Day-1 Input Validation Parity (`checkDairyLimitsValid`, `checkDairyLineValid`, `checkDairyDuplicatesConsistent`, `checkDairyBlendValid`):**
   - `checkDairyLimitsValid lim`: all 7 fractions lie in `[0, 1]`, `lim.minFat ≤ lim.maxFat`, `lim.minTotalSolids ≤ lim.maxTotalSolids`.
   - `checkDairyLineValid (s, x)`: `0 ≤ x`, `0 ≤ s.costPerKg`, unit `[0, 1]` intervals on `fat`, `msnf`, `water`, and `checkSlabBoxValid s.toSlabBox` (`lo ≤ hi` and `sum lo ≤ 1 ≤ sum hi`).
   - `checkDairyDuplicatesConsistent b`: same `name` implies identical `role`, `fat`, `msnf`, `water`, and `costPerKg` (consistent split lots stay allowed).
   - `checkDairyBlendValid lim b`: limits valid ∧ all lines valid ∧ duplicates consistent ∧ `dairyWeightSum b = 1`.
   - Prove `checkDairyBlendValid_nonempty`: via `SlabCore.exists_inSlab`, every line of a valid `DairyBlend` has a mass-closed realization `c.InDairySlab s`.

4. **Compliance & Soundness (`DairyCompliant`, `dairySlabRobust`):**
   - `DairyCompliant lim b r`: `DairyWeightsNonneg b ∧ dairyWeightSum b = 1 ∧ dairyRoleSum .addedWater b = 0 ∧ lim.minRawMilk ≤ dairyRoleSum .rawMilk b ∧ dairyRoleSum .nfdm b ≤ lim.maxNFDM ∧ lim.minFat ≤ dRealSum fatK b r ∧ dRealSum fatK b r ≤ lim.maxFat ∧ lim.minMSNF ≤ dRealSum msnfK b r ∧ lim.minTotalSolids ≤ dRealSum tsK b r ∧ dRealSum tsK b r ≤ lim.maxTotalSolids`.
   - 10-row `dairyRow lim`:
     `0: (+1, 1)`, `1: (-1, -1)`, `2: (-dairyRoleInd .addedWater, 0)`, `3: (+dairyRoleInd .rawMilk, minRawMilk)`, `4: (-dairyRoleInd .nfdm, -maxNFDM)`, `5: (+fat.dSlabLower, minFat)`, `6: (-fat.dSlabUpper, -maxFat)`, `7: (+msnf.dSlabLower, minMSNF)`, `8: (+ts.dSlabLower, minTotalSolids)`, `9: (-ts.dSlabUpper, -maxTotalSolids)`.
   - `buildDairySlabLP` (and `buildDairyBoxLP`), bidirectional bridge theorems (`dairySlabLP_feasible_endpoints`, `dairySlabLP_of_endpoints`, `dairySlabLP_farkas_sound`), `checkDairySlabOptimal`, `checkDairySlabPoR`, `evaluateDairy`, `evaluateDairyWithFarkas` (must guard `xs.length != streams.length` → `.invalid` BEFORE `dairyBlendOf` with `_length_mismatch` / `_length`!), plus frozen wrappers (`checkFrozenDairyBenchmark`, `evaluateFrozenDairyBenchmark`).

5. **Coriolis Silo Metering & `1 kg`-Grid Silo Batch Checker (Zero Gate-3 Gaps):**
   - `structure DairyScaleSpec where` (`batchMassKg : Rat`, `taus : List Rat`) `deriving Repr`
   - `def defaultDairyScale : DairyScaleSpec := ⟨10000, [1/1000, 1/1000, 2/10000, 2/10000, 0]⟩`
     *(10,000 kg silo, `±10 kg` raw milk/raw skim, `±2 kg` cream/condensed skim, `0 kg` closed NFDM chute).*
   - `checkDairyScaleValid streams scale`: `0 < batchMassKg ∧ taus.length == streams.length ∧ taus.all (0 ≤ ·) ∧ vsum streams.length (Vec.ofList taus) < 1`.
   - `buildDairyScaleLP lim streams taus`: rows `0, 1, 2` unshifted; rows `3..9` shifted by `∑ |a_j - rhs| τ_j`, backed by `dairyScaleLP_feasible_sound` via `SlabCore.symMassBox_ratio_ge` (including `P5-03` exact-vs-conservative docstring: exact when `x_j ≥ τ_j`, set `τ_j = 0` for unused streams).
   - `checkDairyScaleOptimal` (using `checkDairyScaleValid`).
   - `checkDairyBatchInputsValid`, `checkDairyBatch`, `evaluateDairyBatch`, `checkDairyBatch_nonempty`, `checkDairyBatch_sound`, `checkDairyOnGrid 1`, `checkDesignatedDairyBatch`, `evaluateDesignatedDairyBatch` (`10,000 kg`, ordered `defaultDairyScale`, `5` streams, `1 kg` integer grid, `.invalid` on malformed/off-grid/wrong-count inputs).

---

## 3. Target Verified Benchmarks (`data/dairy_streams.csv`, USD/kg Batch, `ε = 0`)

Preserved v1, Phase 4, and Phase 5 benchmarks (all 12 exact rationals) must stay untouched.
All 8 Phase 6 targets must be emitted in `RobustFormulation/Phase6Witnesses.lean` via `python python/solve_and_emit.py --emit-phase6 RobustFormulation/Phase6Witnesses.lean`:

| Witness | Exact Value (USD/kg or fraction) | Decimal / Note |
| :--- | :--- | :--- |
| Dairy nominal optimum | `115159/254450` | `$0.452580/kg` |
| Dairy independent-box optimum | `36637127/75256000` | `$0.486833/kg` (Box PoR `13118225223/382977784000` = `+$0.034253/kg`) |
| Dairy equality-slab optimum | `7153/15300` | `$0.467516/kg` (Slab PoR `1162963/77861700` = `+$0.014936/kg`) |
| Box over-conservatism removed | `222418751/11514168000` | `$0.019317/kg` (`56.39%` of box PoR; slab opt fails box row `8` `minTS` only) |
| Tight-TS separation (`maxTS = 129/1000 → 16/125`) | `7153/15300` vs infeasible | Independent box has Farkas ray; slab remains `.verified` at `7153/15300` |
| Silo metering continuous optimum | `2749464859/5868500000` | `$0.468512/kg` (`x_j ≥ τ_j` holds on all 5 streams) |
| `1 kg`-grid `10,000 kg` silo batch sheet | `58567/125000` (`[9387, 582, 5, 26, 0]` kg) | `$0.468536/kg` (`evaluateDesignatedDairyBatch = .verified`) |
| Case B adversarial milkfat | `1847203/61068000` (`< 13/400`) | Nominal opt drops to `3.0248%` fat at mass-closed seasonal lot |

Also emit `checkDesignatedDairyPoR` (`L_dairy`, `streams5`, `nomsDairy`, `ε = 0`), Case C Farkas infeasibility (`streams5.take 3` with `minMSNF = 9/100`), and Case D `21 CFR 131.110(a)` added-water adulteration rejection (`[0, 0, 85/1000, 0, 88/1000, 827/1000]` rejected independently by rows `2`, `3`, `4`).

---

## 4. Required Regressions & Python Suite

### Lean Regressions (`RobustFormulation/Phase6Regressions.lean` & `AxiomAudit.lean`)
- Architecture/import proof check (documented + inspected: `DairyStandardization.lean` has zero FSIS imports).
- Equality-slab vs. independent-box strict separation (default `maxTS = 12.90%` row `[8]` failure) + `maxTS = 12.80%` box-Farkas vs slab-verified separation.
- Empty equality slab (`sum(max) < 1` or `sum(min) > 1`) returns `.invalid`.
- Duplicate stream with conflicting metadata/intervals returns `.invalid`.
- Length mismatch (`7` or `4` weights with Case C Farkas ray) returns `.invalid` on both `evaluateDairyWithFarkas` and `evaluateDairyBatch`.
- Negative `taus`, negative `batchMassKg`, negative `masses`, wrong `taus.length`, off-grid (`9387.5, 581.5`), scaled `1,000 kg` batch, and swapped tolerances rejected as `.invalid` by `evaluateDesignatedDairyBatch` / `evaluateDairyBatch`.
- Exact domain `x_j ≥ τ_j` proven on continuous metering optimum and `1 kg` silo batch sheet; unused-stream `τ = 0` check; Case B adversarial lot < `3.25%`; Case C Farkas; Case D adulteration rows `[2, 3, 4]`.

### Python Emitter & Tests (`python/solve_and_emit.py`, `python/test_solve_and_emit.py`)
- Add `validate_dairy_csv` enforcing exact 3-part nominal closure (`fat + msnf + water == 1`), `0 <= min <= nom <= max <= 1`, duplicate-name rejection, and `sum(min) <= 1 <= sum(max)` equality slab non-emptiness.
- Add full Lean preflight parity upfront (`dairy_limits_valid`, `dairy_line_valid`, `dairy_duplicates_consistent`, `dairy_scale_valid`, `dairy_batch_inputs_valid`, raising `ValueError` on short/long/negative `taus` in `build_dairy_scale_lp` and `dairy_batch_failures`).
- Add `--emit-phase6 PATH` (and `--csv-dairy`) regenerating `Phase6Witnesses.lean` byte-identically, plus clean `21 CFR 131.110` header/doc comments matching Phase 5's refined wording.
- Test all 8 exact Phase 6 rationals, all negative CSV/preflight/scale/grid/Farkas cases, and byte-identical regeneration across **all four witness files** (`Witnesses.lean`, `Phase4Witnesses.lean`, `Phase5Witnesses.lean`, `Phase6Witnesses.lean`).

---

## 5. File Governance & Verification Criteria

- **May Create / Modify:** `RobustFormulation/DairyStandardization.lean`, `RobustFormulation/Phase6Witnesses.lean`, `RobustFormulation/Phase6Regressions.lean`, `RobustFormulation.lean`, `RobustFormulation/AxiomAudit.lean`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `STATE.md`, `DECISIONS.md`.
- **Must Preserve Untouched:** `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, all Phase 1–5 modules (`BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `Witnesses`, `Phase4Witnesses`, `Phase5Witnesses`, `Phase*Regressions`), `SPEC.md`, `data/*.csv`, and all `audits/`.
- **Verification:** `lake build` (`0` warnings/errors), `AxiomAudit.lean` (all theorems standard axioms only, `0` `sorryAx`), `python -m unittest python/test_solve_and_emit.py` (`0` skips in conda SciPy, byte-identical across all 4 witness files), clean frozen diffs, `STATE.md` < `60` lines, commit on local `main` (**do not push**).
