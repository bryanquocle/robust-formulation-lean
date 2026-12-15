# Phase 7 Implementation Handoff for Claude Code

**Date:** 2026-12-14
**Architect & Auditor:** Gemini
**Repository Base:** `82040a3` (Phases 1–6 Closed) + Phase 7 spec-freeze commit on local `main`
**Contract:** `SPEC.md §10` & `data/cpg_bar_ingredients.csv`
**Regulatory Anchor:** `21 CFR 101.9` (Nutrition Facts rounding & Class I/II `80%`/`120%` tolerances), `21 CFR 101.12` (RACC = `40 g`), `21 CFR 101.54` (High Fiber + Fat Disclosure), `21 CFR 101.61` (Low Sodium), `21 CFR 101.13(h)` (Disclosure Ceilings)
**Choice:** `7A + C2` (Class II protein without PDCAAS claim; `SlabBox 7` disjoint macros splitting soluble `2 kcal/g` and insoluble `0 kcal/g` dietary fiber per `21 CFR 101.9(c)(1)(i)(C)`)
**Constraint:** Core Lean `v4.36.0` only (**zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide` / `ofReduceBool`**, standard axioms `[propext, Classical.choice, Quot.sound]` only). Do **not** push to GitHub.

---

## 1. Non-Negotiable Architectural Proof Rule

Phase 7 extends the category-agnostic proof architecture to a third federal regulatory regime (**FDA CPG Nutrition Labeling**) on **untouched `SlabCore.lean`**:
- `RobustFormulation/CpgLabeling.lean` must import **ONLY** `RobustFormulation.SlabCore` and `RobustFormulation.Checker` (no imports of meat or dairy modules; zero references to `FSISLimits`, `IngredientBox`, `DairyLimits`, `DairyStream`, `Witnesses`, or `Phase6Witnesses`). Enforced by an import-isolation test in `python/test_solve_and_emit.py`.
- **Zero edits** to `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, all Phase 1–6 modules, all Phase 1–6 CSVs, `SPEC.md`, and all `audits/`.

---

## 2. Exact Lean Module & Theorem Obligations

### Module 1: `RobustFormulation/CpgLabeling.lean`

*(Prefix domain identifiers with `cpg` / `Cpg` / `g` so the module coexists cleanly with meat and dairy namespaces.)*

1. **Domain Types:**
   - `inductive CpgRole | grainBase | solubleFiber | insolubleFiber | cocoaFlavor | nutSeed | binderSyrup | salt deriving Repr, DecidableEq, BEq`
   - `structure CpgIngredient where`
     - `name : String`, `role : CpgRole`
     - `unsatFat satFat protein availCarb solFiber insolFiber moisture residual sodium : Interval`
     - `costPerKg : Rat`
     `deriving Repr, DecidableEq`
   - `structure CpgComp where` (`unsatFat satFat protein availCarb solFiber insolFiber moisture : Rat`) `deriving Repr, DecidableEq`
   - `structure CpgLabel where` (`servingG declCalories declTotalFat declSatFat declFiber declProtein declSodiumMg : Rat`) `deriving Repr, DecidableEq`
     - `def defaultCpgLabel : CpgLabel := ⟨40, 120, 5/2, 1, 6, 4, 120⟩`
   - `structure CpgLimits where`
     - `label : CpgLabel`
     - `minGrainBase maxInsolFiberAdded minCocoa minNutSeed minBinderSyrup minSalt maxSalt minMoisture maxMoisture maxFatClaimG minHighFiberG maxLowSodiumMg : Rat`
     `deriving Repr, DecidableEq`
   - `def defaultCpgLimits : CpgLimits :=`
     - `label := defaultCpgLabel`
     - `minGrainBase := 2/5` (`40%`), `maxInsolFiberAdded := 2/25` (`8%`), `minCocoa := 1/20` (`5%`), `minNutSeed := 1/50` (`2%`), `minBinderSyrup := 11/50` (`22%`), `minSalt := 1/200` (`0.5%`), `maxSalt := 7/1000` (`0.7%`), `minMoisture := 7/100` (`7%`), `maxMoisture := 4/25` (`16%`)
     - Statutory claim thresholds (`40 g` RACC, `21 CFR 101.12` Table 2): `maxFatClaimG := 3` (`21 CFR 101.54(d)(1)` + `101.62(b)(2)` disclosure-free Low Fat), `minHighFiberG := 28/5` (`20%` of `28 g` DRV per `21 CFR 101.54(b)`), `maxLowSodiumMg := 140` (`21 CFR 101.61(b)(4)` Low Sodium).
     - *(Docstring must separate statutory `21 CFR 101.9(c),(g)` / `101.54` / `101.61` / `101.13(h)` requirements from house formulation specs, and state explicit TCB exclusions: supplier COA honesty, 12-unit AOAC composite analytical variance `101.9(g)(2)`, baking moisture shrink `Y = 1` cold-pressed only, added vs. intrinsic sugars, cholesterol, trans fat, micronutrients/vitamins, PDCAAS protein claims `101.9(c)(7)`, allergen declarations, and NIST Handbook 133 net-weight checkweighing.)*
   - `abbrev CpgBlend := List (CpgIngredient × Rat)`

2. **7-Coordinate Disjoint Macronutrient Slab via `SlabCore` (`sumLo = 1 - residual.hi`, `sumHi = 1 - residual.lo`):**
   - `CpgIngredient.toSlabBox` builds `SlabBox 7` over `[unsatFat, satFat, protein, availCarb, solFiber, insolFiber, moisture]` with `sumLo := 1 - s.residual.hi` and `sumHi := 1 - s.residual.lo`.
   - `CpgComp.InCpgSlab s`: every coordinate `0..6` lies in its interval, `1 - s.residual.hi ≤ sum7 c ≤ 1 - s.residual.lo` (equivalently `residual.lo ≤ 1 - sum7 c ≤ residual.hi`), and `RealizesCpg b r` (all `i < b.length` satisfy `InCpgSlab`).
   - Also keep `Na`: for admissible sodium vector `naVec`, `∀ i, naVec i ∈ (b[i].1).sodium`, and because `checkCpgLineValid` enforces `s.sodium.hi ≤ s.residual.lo`, prove `cpgMassConservation` (every lot satisfies `(c_0 + ... + c_6) + na ≤ 1`).
   - `CpgLinCoeff` (`unsatFat satFat protein availCarb solFiber insolFiber moisture : Rat`), functionals `totalFatK = [1,1,0,0,0,0,0]`, `satFatK = [0,1,0,0,0,0,0]`, `proteinK = [0,0,1,0,0,0,0]`, `fiberK = [0,0,0,0,1,1,0]`, `moistureK = [0,0,0,0,0,0,1]`, `kcalK = [9,9,4,4,2,0,0]`, plus `gSlabUpper`, `gSlabLower`, `gBoxUpper`, `gBoxLower` delegated directly to `SlabCore.slabUpper 7` / `slabLower 7` / `boxUpper 7` / `boxLower 7` with `gEval_le_slabUpper` and `gSlabLower_le_eval`.

3. **Day-1 Input & FDA Rounding-Grid Validation (`21 CFR 101.9(c)` + Phase 6 Gate 3 Parity):**
   - `def isExactGridStep (q step : Rat) : Bool := let r := q / step; r.den == 1 && decide (0 ≤ r.num)` (exact non-negative integer multiple of `step`).
   - `def checkCpgLabelValid (lbl : CpgLabel) : Bool`:
     - `0 < lbl.servingG`
     - Calories (`101.9(c)(1)`): `lbl.declCalories = 0` OR (`5 ≤ declCalories ≤ 50` ∧ mult `5`) OR (`50 < declCalories` ∧ mult `10`)
     - Total Fat & Sat Fat (`101.9(c)(2)`): each is `0`, OR (`1/2 ≤ v ≤ 5` ∧ mult `1/2`), OR (`5 < v` ∧ mult `1`), AND `lbl.declSatFat ≤ lbl.declTotalFat`
     - Fiber & Protein (`101.9(c)(6)-(7)`): each is `0` OR (`1 ≤ v` ∧ mult `1`)
     - Sodium mg (`101.9(c)(4)`): `lbl.declSodiumMg = 0`, OR (`5 ≤ v ≤ 140` ∧ mult `5`), OR (`140 < v` ∧ mult `10`)
   - `def cpgTrimName (n : String) : List Char := ((n.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse` (avoid `String.trimAscii`, which stalls in kernel reduction).
   - `def checkCpgLimitsValid (lim : CpgLimits) : Bool`: `checkCpgLabelValid lim.label` ∧ all fraction role/moisture bounds in `[0, 1]` ∧ `lim.minSalt ≤ lim.maxSalt` ∧ `lim.minMoisture ≤ lim.maxMoisture` ∧ `0 ≤ lim.maxFatClaimG` ∧ `0 ≤ lim.minHighFiberG` ∧ `0 ≤ lim.maxLowSodiumMg`.
   - `def checkCpgLineValid (l : CpgIngredient × Rat) : Bool`: non-blank trimmed name ∧ `0 ≤ l.2` ∧ `0 ≤ costPerKg` ∧ all 9 intervals (`7` slab coords + `residual` + `sodium`) are `[0, 1]` unit intervals ∧ `l.1.sodium.hi ≤ l.1.residual.lo` ∧ `checkSlabBoxValid l.1.toSlabBox`.
   - `def checkCpgDuplicatesConsistent (b : CpgBlend) : Bool`: identical `cpgTrimName` implies `cpgSameMeta` (identical `role`, all 9 intervals, `costPerKg`).
   - `def checkCpgBlendValid (lim : CpgLimits) (b : CpgBlend) : Bool` + constructive non-emptiness theorem `checkCpgBlendValid_nonempty` via `SlabCore.exists_inSlab`.

4. **Statutory Compliance, Bridges, and Disclosure Implication (`CpgCompliant`, `cpgSlabRobust`):**
   - `CpgCompliant lim b r na`: all weights `≥ 0`, `cpgWeightSum b = 1`, `∀ i, na i ∈ b[i].sodium`, role bounds `2–8`, `120%` kcal (`≤ 6/5 * declCalories / servingG`), `120%` total fat, `totalFat ≤ maxFatClaimG / servingG` (`101.54(d)(1)`), `120%` sat fat, Class I fiber `≥ declFiber / servingG` (`101.9(g)(4)(i)`), High Fiber `≥ minHighFiberG / servingG` (`101.54(b)`), Class II protein `≥ 4/5 * declProtein / servingG` (`101.9(g)(4)(ii)`), `120%` sodium (`g/g`, dividing mg by `1000 * servingG`), Low Sodium `≤ maxLowSodiumMg / (1000 * servingG)` (`101.61(b)(4)`), moisture `[minMoisture, maxMoisture]`.
   - **Disclosure Theorem:** Prove `cpgCompliant_disclosure_clear` for `defaultCpgLimits`: any compliant lot satisfies `totalFat ≤ 13 g`, `satFat ≤ 4 g`, `sodium ≤ 480 mg` per `40 g` serving (`21 CFR 101.13(h)(1)`).
   - **20-Row `cpgRow lim`:**
     - `0: (+1, 1)`, `1: (-1, -1)` (`sum x = 1`)
     - `2: (+ind .grainBase, minGrainBase)` (`40%`)
     - `3: (-ind .insolubleFiber, -maxInsolFiberAdded)` (`-8%`)
     - `4: (+ind .cocoaFlavor, minCocoa)` (`5%`)
     - `5: (+ind .nutSeed, minNutSeed)` (`2%`)
     - `6: (+ind .binderSyrup, minBinderSyrup)` (`22%`)
     - `7: (+ind .salt, minSalt)` (`0.5%`), `8: (-ind .salt, -maxSalt)` (`-0.7%`)
     - `9: (-kcal.gSlabUpper, -(6/5) * declCalories / servingG)`
     - `10: (-fat.gSlabUpper, -(6/5) * declTotalFat / servingG)`
     - `11: (-fat.gSlabUpper, -maxFatClaimG / servingG)`
     - `12: (-sfat.gSlabUpper, -(6/5) * declSatFat / servingG)`
     - `13: (+fib.gSlabLower, declFiber / servingG)`
     - `14: (+fib.gSlabLower, minHighFiberG / servingG)`
     - `15: (+prot.gSlabLower, (4/5) * declProtein / servingG)`
     - `16: (-sodium.hi, -(6/5) * declSodiumMg / (1000 * servingG))`
     - `17: (-sodium.hi, -maxLowSodiumMg / (1000 * servingG))`
     - `18: (+mois.gSlabLower, minMoisture)`, `19: (-mois.gSlabUpper, -maxMoisture)`
   - `buildCpgSlabLP`, `buildCpgBoxLP`, bidirectional bridges (`cpgSlabLP_feasible_endpoints`, `cpgSlabLP_of_endpoints`, `cpgSlabLP_farkas_sound`, `cpgBoxLP_*`), `checkCpgSlabOptimal`, `checkCpgSlabPoR`, `evaluateCpg`, **length-guarded** `evaluateCpgWithFarkas` (`xs.length != ings.length → .invalid` BEFORE `cpgBlendOf`, with `_length_mismatch` / `_length` theorems), plus Tier 2 frozen benchmark wrappers (`checkFrozenCpgBenchmark`, `evaluateFrozenCpgBenchmark`).

5. **`500 kg` Scale Metering & 3-Tier `0.1 kg`-Grid Batch Sheet Verifier:**
   - `structure CpgScaleSpec where` (`batchMassKg : Rat`, `taus : List Rat`) `deriving Repr, DecidableEq`
   - `def defaultCpgScale : CpgScaleSpec := ⟨500, [1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/10000]⟩`
     *(500 kg mixer batch = `12,500` bars of `40 g`; `±0.5 kg` bulk hopper bins `0–5`, `±0.05 kg` micro-scale `sea_salt` bin `6`.)*
   - `checkCpgScaleValid`, `buildCpgScaleLP` (rows `0–1` unshifted; rows `2–19` shifted via `SlabCore.symMassBox_ratio_ge`, with `P5-03` exact-vs-conservative docstring), `checkCpgScaleOptimal`.
   - `checkCpgBatchInputsValid`, `checkCpgBatch`, `evaluateCpgBatch`, `checkCpgBatch_nonempty`, `checkCpgBatch_sound`, `checkCpgBatch_length`.
   - `checkCpgOnGrid (gridDen : Nat) (masses : List Rat) : Bool` (`gridDen = 10` for `0.1 kg` increments).
   - `canonicalCpgRoles : List CpgRole := [.grainBase, .solubleFiber, .insolubleFiber, .cocoaFlavor, .nutSeed, .binderSyrup, .salt]`, `isCanonicalCpgRoles`, `checkCpgNamesTrimmedDistinct`, `isDesignatedCpgLimits`, `isDesignatedCpgScale`.
   - Tier 2 Designated Batch Verifier: `checkDesignatedCpgBatch`, `evaluateDesignatedCpgBatch` (requires valid inputs ∧ `lim = defaultCpgLimits` ∧ `scale = defaultCpgScale` ∧ `isCanonicalCpgRoles` ∧ `checkCpgNamesTrimmedDistinct` ∧ `checkCpgOnGrid 10 masses`; returns `.invalid` on any precondition failure), with `checkDesignatedCpgBatch_sound`, `checkDesignatedCpgBatch_length`, `evaluateDesignatedCpgBatch_verified_sound`.

### Module 2: `RobustFormulation/Phase7Witnesses.lean` (generated by `python/solve_and_emit.py --emit-phase7`)
Include all benchmark witnesses, exact `decide +kernel` theorems, **Tier 3 Frozen Batch Wrapper** (`checkFrozenCpgBatchSheet`, `evaluateFrozenCpgBatchSheet`, `frozen_cpg_batch_verified`, `_sound`, `_verified_sound` binding `Lcpg`, `bars7`, `defaultCpgScale`), and explicit `0.368 mg/bar` worst-case protein margin docstring on `cpg_batch_sound`.

---

## 3. Target Verified Benchmarks (`data/cpg_bar_ingredients.csv`, USD/kg Batch, `ε = 0`)

All 20 frozen Phase 1–6 benchmarks (12 meat + 8 dairy) must remain untouched. All 10 Phase 7 targets below must match identically:

| Witness | Exact Value (USD/kg or fraction) | Decimal / Role |
| :--- | :--- | :--- |
| Nominal optimum (`defaultCpgLabel`) | `852307/380000` | `$2.242913/kg` |
| Independent-box optimum | `8435529/3595000` | `$2.346461/kg` (Box PoR `28291471/273220000` = `+$0.103548/kg`) |
| `SlabBox 7` optimum | `2111917/907200` | `$2.327951/kg` (Slab PoR `36644437/430920000` = `+$0.085038/kg`) |
| Box over-conservatism removed | `301851469/16306920000` | `$0.018511/kg` (`17.88%` of box PoR; slab opt fails box row `9` `kcal_120` only) |
| Tight-calorie separation (`declCalories = 110`) | `9915709/3546250` vs infeasible | Independent box has Farkas ray; `SlabBox 7` remains `.verified` at `$2.796111/kg` |
| `500 kg` scale continuous optimum | `156080833029/65590000000` | `$2.379644/kg` (`x_j ≥ τ_j` holds on all 7 bins) |
| `0.1 kg`-grid `500 kg` batch sheet (`[290.3, 17.3, 39.3, 28.9, 10.6, 111.0, 2.6]` kg) | `119137/50000` | `$2.382740/kg` (`evaluateDesignatedCpgBatch` & `evaluateFrozenCpgBatchSheet` = `.verified`; worst-case protein `800172/250025 g/bar`, margin `92/250025 ≈ 0.368 mg/bar`) |
| Case B1 rounding trap (`5.6 g` nominal -> `6 g` label) | `1689449/760000` (`[48333/76000, 0, 1019/15200, 1/20, 1/50, 11/50, 7/1000]`) | `$2.222959/kg`; meets `101.54(b)` `5.60 g` (`28/5`) at nominal, rounds up to `6 g` (`101.9(c)(6)`), fails Class I `≥ 6.0 g` (`101.9(g)(4)(i)`) even at nominal |
| Case B2 adverse COA fiber | `382949/76000` vs `6` | Nominal opt drops to `5.0388 g/bar` (`< 5.6 g` High Fiber & `< 6.0 g` Class I) on a mass-closed COA lot; slab opt holds exact `6 g` |
| Case C (`declCalories = 100`) & Case D (`40 g` claims) | Farkas `.infeasible` / rows `[8, 10, 11, 16, 17]` & `[10, 11]` | `declCalories = 100` certified `.infeasible`; high-fat + salt `[50/100, 6/100, 8/100, 5/100, 8/100, 22/100, 1/100]` fails `[8, 10, 11, 16, 17]`; `[503/1000, 60/1000, 80/1000, 50/1000, 80/1000, 220/1000, 7/1000]` fails `[10, 11]` |

Also emit `checkDesignatedCpgPoR` (`Lcpg`, `bars7`, `nomsCpg`, `ε = 0`) and `cpgCompliant_disclosure_clear` verification.

---

## 4. Required Lean Regressions & Python Suite

### Lean Regressions (`RobustFormulation/Phase7Regressions.lean` & `AxiomAudit.lean`)
Include all Gate-3 hardening regressions upfront (zero post-hoc Gate-3 surprises):
- Architectural check documented/inspected: `CpgLabeling.lean` imports only `SlabCore` and `Checker`.
- `SlabBox 7` vs independent-box separation (`[9]` kcal failure) + Tight-Calorie `110 kcal` (box Farkas vs slab verified).
- FDA rounding-grid rejections (`checkCpgLabelValid = false` -> `evaluateCpg = .invalid`): invalid `declCalories = 123`, `25`, `125`? Wait: `25` is valid (`5..50` mult `5`), `27` is invalid (`5..50` non-mult `5`), `125` invalid (`> 50` non-mult `10`), invalid `declTotalFat = 2.3`, `declSatFat > declTotalFat`, `declSodiumMg = 117` or `145` (`> 140` non-mult `10`).
- Physical conservation guard: `sodium.hi > residual.lo` rejected as `.invalid`.
- Empty slab (`sum(lo) > 1 - r_lo` or `sum(hi) < 1 - r_hi`) returns `.invalid`.
- Trimmed duplicate name (`"rolled_oats "` vs `"rolled_oats"`) with conflicting metadata -> `.invalid`; with identical metadata under generic `evaluateCpgBatch` -> permitted, under designated/frozen -> `.invalid` (`checkCpgNamesTrimmedDistinct`).
- Length mismatch (`8` or `6` weights with Case C Farkas ray) returns `.invalid` on both `evaluateCpgWithFarkas` and `evaluateCpgBatch`.
- Permuted role order, relaxed limits, swapped `taus`, wrong length, off-grid masses (`290.35, 17.25`), negative `taus`/`batchMassKg`/`masses` rejected as `.invalid` by `evaluateDesignatedCpgBatch` / `evaluateFrozenCpgBatchSheet`.
- Exact domain `x_j ≥ τ_j` proven on continuous scale optimum and `0.1 kg` batch sheet; disclosure implication theorem `cpgCompliant_disclosure_clear`; Case B1 rounding trap; Case B2 adverse COA lot; Case C Farkas; Case D `[8, 10, 11, 16, 17]` and `[10, 11]`.

### Python Emitter & Tests (`python/solve_and_emit.py`, `python/test_solve_and_emit.py`)
- Exact `Fraction(parse_decimal(...))` ingestion everywhere in `validate_cpg_csv` / `load_cpg_ingredients` (invariant under `decimal` prec `4, 28, 50`): enforce exact 8-part nominal closure `sum(7 coords) + residual_nom == 1`, `0 <= min <= nom <= max <= 1`, non-empty `SlabBox 7`, `sodium_max <= residual_min`, valid `CPG_ROLES`, clean non-empty unpadded NFC-distinct identifier hygiene (no quotes, backslashes, or control characters).
- Immutable Phase 7 constants from day 1: `tuple` / `MappingProxyType` / `@dataclass(frozen=True)` for `CPG_ROLES`, `CPG_K` (all nested vectors tuples), `DEFAULT_CPG_LABEL`, `DEFAULT_CPG_LIMITS`, `DEFAULT_CPG_TAUS`, `FROZEN_CPG_INGREDIENTS`, `CPG_BATCH_SHEET`, `CASE_D_CPG`.
- Full Lean-parity preflight upfront (`cpg_label_valid`, `cpg_limits_valid`, `cpg_line_valid`, `cpg_duplicates_consistent`, `cpg_scale_valid`, `cpg_batch_inputs_valid`, raising `ValueError` on malformed inputs/lengths in `build_cpg_scale_lp` and `cpg_batch_failures`) plus Tier 3 `check_frozen_cpg_batch_sheet` + lossless `lean_str` emission.
- Add `--emit-phase7 PATH` and `--csv-cpg`.
- Test all 10 Phase 7 rationals, import-isolation of `CpgLabeling.lean`, immutability of every Phase 7 constant, `decimal` prec `4/28/50` invariance, all invalid rounding-grid/CSV/preflight/designation/grid/Farkas cases, and **byte-identical regeneration across all 5 witness files** (`Witnesses.lean`, `Phase4Witnesses.lean`, `Phase5Witnesses.lean`, `Phase6Witnesses.lean`, `Phase7Witnesses.lean`).

---

## 5. File Governance & Verification Criteria

- **May Create / Modify:** `RobustFormulation/CpgLabeling.lean`, `RobustFormulation/Phase7Witnesses.lean`, `RobustFormulation/Phase7Regressions.lean`, `RobustFormulation.lean`, `RobustFormulation/AxiomAudit.lean`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `STATE.md`, `DECISIONS.md`.
- **Must Preserve Untouched:** `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, all Phase 1–6 Lean modules (`BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `DairyStandardization`, `Witnesses`, `Phase4Witnesses`, `Phase5Witnesses`, `Phase6Witnesses`, `Phase2..6Regressions`), `SPEC.md`, `data/*.csv`, and all `audits/`.
- **Verification:** `lake build` (`0` warnings/errors), `AxiomAudit.lean` (all theorems standard axioms only, `0` `sorryAx`/`ofReduceBool`/`native_decide`), `Phase5Attack.lean` exit `0`, `Phase6Attack.lean` exit `1` (7 errors unchanged), `python -m unittest python/test_solve_and_emit.py` (`0` skips in conda SciPy, byte-identical across all 5 witness files), clean frozen diffs (`git diff <spec-freeze-hash> HEAD` empty on core/Phase 1–6/CSVs/`audits/`/`SPEC.md`), `STATE.md` < `60` lines, commit on local `main` (**do not push**).
