# Phase 8.1 Implementation Handoff for Claude Code (Track E Operational Robustness)

**Date:** 2026-12-15
**Architect & Auditor:** Gemini
**Repository Base:** `cc4d368` (Phases 1–8 Closed) + Phase 8.1 spec-freeze commit on local `main`
**Contract:** `SPEC.md §12` & `data/biosecurity_ration_stocks.csv`
**Scope:** Track E closure for `P8-02b` (universal fiber energy `e_fib ∈ [0, 2000] kcal/kg`), `P8-09` (individual portion-size heterogeneity `α ∈ [1 - δ_p, 1 + δ_p]` + explicit `BioMargins` operational guardbands), and the **Baseline `±2%` vs Resilient `±5%` Feasibility Cliff**.
**Constraint:** Core Lean `v4.36.0` only (**zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide` / `ofReduceBool`**, standard axioms `[propext, Classical.choice, Quot.sound]` only); Python `C:\Users\bryan\anaconda3\python.exe` (**Python `3.9.7`**, SciPy `1.7.1`). Do **not** push to GitHub.

---

## 1. Non-Negotiable Architectural Isolation Rule

Phase 8.1 is an **additive layer** on untouched Phases 1–8:
- `RobustFormulation/BioOperational.lean` must import **ONLY** `RobustFormulation.SlabCore`, `RobustFormulation.Checker`, and `RobustFormulation.BiosecurityRation` (zero imports of meat, dairy, CPG, or witness/regression modules; zero references to `FSISLimits`, `IngredientBox`, `DairyLimits`, `DairyStream`, `CpgLimits`, `CpgIngredient`, or `Witnesses`..`Phase8Witnesses`). Enforce this in `python/test_solve_and_emit.py`.
- **Zero edits** to `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, `BiosecurityRation.lean`, all Phase 1–8 Lean modules, all `data/*.csv`, `SPEC.md`, and all `audits/`.
- Preserve ALL **49 closed benchmarks** (12 meat + 8 dairy + 10 CPG + 12 historical `500 µg` biosecurity + 7 Sphere 2018 `550 µg` biosecurity) and all **6 witness files** byte-identically (`--emit` .. `--emit-phase8`).

---

## 2. Exact Lean Module & Theorem Obligations

### Module 1: `RobustFormulation/BioOperational.lean`

1. **Operational Guardband & Uncertainty Types:**
   - `structure BioMargins where` (`marginKcal marginProtShare marginFatShare marginLysineG marginVitAUg marginDonUg marginCapKg : Rat`) `deriving Repr, DecidableEq`
   - `def zeroBioMargins : BioMargins := ⟨0, 0, 0, 0, 0, 0, 0⟩`
   - `def defaultBioMargins : BioMargins := ⟨25, 1/200, 1/200, 0, 20, 3, 1/200⟩`
   - `def BioMargins.Nonneg (m : BioMargins) : Prop` & `def checkBioMarginsValid (m : BioMargins) : Bool` + `_sound`.
   - `structure BioOpSpec where` (`fibMax deltaP : Rat`, `margins : BioMargins`) `deriving Repr, DecidableEq`
   - `def defaultBioOpSpec : BioOpSpec := ⟨2000, 1/20, defaultBioMargins⟩`
   - `def unbufferedOpSpec (fibMax deltaP : Rat) : BioOpSpec := ⟨fibMax, deltaP, zeroBioMargins⟩`
   - `def checkBioOpSpecValid (op : BioOpSpec) : Bool := decide (0 ≤ op.fibMax) && decide (0 ≤ op.deltaP) && decide (op.deltaP < 1) && checkBioMarginsValid op.margins`
   - `def resilientCaps : List Rat := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 3/50]`
   - `def resilientDepot : BioDepotSpec := ⟨1000, [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 1/5000]⟩`

2. **Exact Limit & Cap Tightening (`tightenBioCaps`, `tightenBioOpLimits`):**
   - `def tightenBioCaps (caps : List Rat) (buf : Rat) : List Rat := caps.map (fun c => if c = 0 then 0 else c - buf)`
     *(Note: when `0 < c < buf`, `c - buf < 0` so `checkBioCapsValid` rejects it as `.invalid` — never clamp silently to `0`!)*
   - `def tightenBioOpLimits (lim : BioLimits) (op : BioOpSpec) : BioLimits`:
     - `minKcal := (lim.minKcal + op.margins.marginKcal) / (1 - op.deltaP)`
     - `minProtShare := lim.minProtShare + op.margins.marginProtShare`
     - `minFatShare := lim.minFatShare + op.margins.marginFatShare`
     - `minLysineG := (lim.minLysineG + op.margins.marginLysineG) / (1 - op.deltaP)`
     - `minVitAUg := (lim.minVitAUg + op.margins.marginVitAUg) / (1 - op.deltaP)`
     - `maxVitAUg := lim.maxVitAUg / (1 + op.deltaP)`
     - `maxDonUg := (lim.maxDonUg - op.margins.marginDonUg) / (1 + op.deltaP)`
     - `maxSugarKg := lim.maxSugarKg / (1 + op.deltaP)`
     - All other fields unchanged from `lim`.
   - `def checkBioOpValid (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) : Bool := checkBioLimitsValid lim && checkBioCapsValid caps && checkBioOpSpecValid op && checkBioLimitsValid (tightenBioOpLimits lim op) && checkBioCapsValid (tightenBioCaps caps op.margins.marginCapKg)`
   - **Monotonicity Lemma:** Prove `tightenBioOpLimits_valid` / `bioOp_margins_monotone`: any valid operational ration with `op` and nonnegative margins implies compliance under `unbufferedOpSpec op.fibMax op.deltaP` AND at `op2 ≤ op` (`fibMax2 ≤ fibMax`, `deltaP2 ≤ deltaP`, `margins2 ≤ margins`).

3. **Universal Compliance Predicate (`BioPortionCompliant` & `BioOpSlabCompliant`):**
   - `def BioPortionCompliant (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) (r : List BioComp) (lys vitA afl don : List Rat) (eFib α : Rat) : Prop`:
     - Weight bounds, Layer-1 commodity validity, `caps.length = b.length` and `bWeightAt b j ≤ tightenBioCaps caps op.margins.marginCapKg |>.getD j 0`, trace realizations;
     - `0 ≤ eFib ∧ eFib ≤ op.fibMax` and `1 - op.deltaP ≤ α ∧ α ≤ 1 + op.deltaP` (hypothesized on callers via `BioOpSlabCompliant`);
     - Individual portion energy at fiber factor `eFib`: `lim.minKcal + op.margins.marginKcal ≤ α * bRealSum (bKcalKWith eFib) b r`;
     - Portion protein & fat energy shares (`protShareKWith` / `fatShareKWith` invariant to `α > 0`):
       `(lim.minProtShare + op.margins.marginProtShare) * bRealSum (bKcalKWith eFib) b r ≤ 4000 * bRealSum bProteinK b r` and symmetric fat share;
     - Portion lysine & Vit A floors, Vit A UL, DON ceiling (`α * bTrSum b don ≤ lim.maxDonUg - op.margins.marginDonUg`), sugar ceiling (`α * bRoleSum .sugarStaple b ≤ lim.maxSugarKg`), plus batch-level mass (`[minRationKg, maxRationKg]`) and moisture (`≤ maxMoisture * bWeightSum b`).
   - `def BioOpSlabCompliant (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) : Prop := ∀ r lys vitA afl don eFib α, RealizesBio b r → RealizesTr (·.lysine) b lys → RealizesTr (·.vitA) b vitA → RealizesTr (·.aflatoxin) b afl → RealizesTr (·.don) b don → 0 ≤ eFib → eFib ≤ op.fibMax → 1 - op.deltaP ≤ α → α ≤ 1 + op.deltaP → BioPortionCompliant lim caps op b r lys vitA afl don eFib α`
   - **Key Theorems:**
     - **Fiber Energy Reduction (`bioOp_fiber_kcal_mono`, `bioOp_fiber_prot_mono`, `bioOp_fiber_fat_mono`):** Using `0 ≤ c.fiber` (from `c.InBioBox s` + `checkUnitInterval s.fiber` + `BioWeightsNonneg`), prove `bRealSum (bKcalKWith 0) b r ≤ bRealSum (bKcalKWith eFib) b r`, `bRealSum (bProtShareKWith p op.fibMax) b r ≤ bRealSum (bProtShareKWith p eFib) b r`, and `bRealSum (bFatShareKWith f op.fibMax) b r ≤ bRealSum (bFatShareKWith f eFib) b r` for all `0 ≤ eFib ≤ op.fibMax`!
     - **Portion Reduction (`bioOp_portion_floor_div`, `bioOp_portion_ceil_div`):** Prove `T / (1 - δ) ≤ V → (1 - δ) ≤ α → T ≤ α * V` and `V ≤ U / (1 + δ) → α ≤ (1 + δ) → α * V ≤ U` for `0 ≤ δ < 1`.
     - **End-to-End Bridge:** Prove that `bioOpRowsHold` (`11 + n` rows where Row `2` uses `bKcalKWith 0`, Rows `3–4` use `bProtShareKWith effProt op.fibMax` and `bFatShareKWith effFat op.fibMax`, and all remaining rows use `tightenBioOpLimits lim op` and `tightenBioCaps caps op.margins.marginCapKg`) implies `BioOpSlabCompliant lim caps op b`!

4. **LP Builders, Bridge Theorems, Scale Deployability, 3-Tier Depot Sheets:**
   - `bioOpRow`, `buildBioOpSlabLP`, `bioOpSlabLP_feasible_endpoints`, `bioOpSlabLP_of_endpoints`, `bioOpSlabLP_farkas_sound`, `checkBioOpSlabOptimal` + `_sound`, `evaluateBioOp`, length-guarded `evaluateBioOpWithFarkas` (`xs` & `caps` length guards), `buildBioOpScaleLP`, `checkBioOpScaleOptimal` + `_sound`, `checkBioOpScaleDeployable` + `checkBioOpScaleDeployable_implies_depot` (using `bioScaleSheet`), `checkBioOpDepotInputsValid`, `checkBioOpDepotBatch` + `_nonempty` + `_sound` (proving `∀ m` in depot box, `BioOpSlabCompliant lim caps op (bioRationOf ss (m / P))`), Tier 2 `checkDesignatedOpDepotBatch` / `evaluateDesignatedOpDepotBatch` (binding `sphere2018BioLimits`, `resilientCaps`, `resilientDepot`, `defaultBioOpSpec`, canonical roles, distinct trimmed names, `0.1 kg` grid).

### Module 2: `RobustFormulation/Phase8_1Witnesses.lean` (generated via `--emit-phase8-1`)
Emit all 9 exact rational witnesses (`decide +kernel` verified, zero `sorry`), Tier 3 `checkFrozenOpDepotSheet` / `evaluateFrozenOpDepotSheet` bound to `stocks7`, `op_scale_deployable`, and `op_guard_depot_sound` proving every `±Pτ` weighing of `opGuardDepotSheet` satisfies `BioOpSlabCompliant sphere2018BioLimits resilientCaps defaultBioOpSpec` (which simultaneously universally quantifies over ALL COA lots, ALL `e_fib ∈ [0, 2000] kcal/kg`, AND ALL recipient portions `α ∈ [0.95, 1.05]`).

### Module 3: `RobustFormulation/Phase8_1Regressions.lean` + `AxiomAudit.lean` + `RobustFormulation.lean`
Include kernel-checked regressions:
- Invalid specs rejected (`deltaP = 1`, `deltaP = -1`, `fibMax = -1`, negative margins in `BioMargins`, `0 < cap < marginCapKg` returning `.invalid`);
- `evaluateBioOpWithFarkas` rejecting mismatched `xs` or `caps` even with valid Farkas ray;
- Baseline `±2%` cliff & Rescue `±10%` cliff Farkas certificates verified;
- `sphereDepotSheet` from Phase 8 fails unbuffered `±5%` portion + `fib[0, 2000]` (`.indeterminate`), while `opGuardDepotSheet` (`[63/2, 3439/10, 1439/10, 318/5, 0, 17/10, 161/10]`) passes all 3 tiers (`evaluateFrozenOpDepotSheet = .verified`) AND clears statutory `unbufferedOpSpec 2000 (1/20)` at extreme corners `(eFib = 0, α = 19/20)` and `(eFib = 2000, α = 21/20)`.

---

## 3. Exact Target Verified Benchmarks (`SPEC.md §12.3`, `ε = 0`)

| # | Scenario | Exact Value | Decimal / Meaning |
| :--- | :--- | :--- | :--- |
| 1 | Sphere 2018 `e_fib ∈ [0, 2000]` slab (`baselineCaps`, `δ_p = 0`) | `70956914784/153820375375` | `$0.461297/person-day`; Fiber-Energy PoR `1499258518804010706/194217782633127557375` (`+$0.007719`) |
| 2 | Baseline `±2%` portion cliff (`baselineCaps`, `δ_p = 1/50`) | `.infeasible` | Farkas ray (active rows `[2, 3, 4, 6, 8, 12, 13, 17]`) |
| 3 | Resilient `±2%` slab (`resilientCaps`, `δ_p = 1/50`) | `4738604749783/9988966728125` | `$0.474384/person-day` |
| 4 | Resilient `±5%` slab (`resilientCaps`, `δ_p = 1/20`) | `156609901651393/312595899962500` | `$0.500998/person-day` |
| 5 | Resilient `±5%` scale (`resilientCaps`, `resilientDepot`, `δ_p = 1/20`) | `31833709962186283/62519179992500000` | `$0.509183/person-day`, `x_j ≥ τ_j`, deployable `= true` |
| 6 | Rescue `±5%` slab (`rescueCaps`, legume = 0, `δ_p = 1/20`) | `5870674289371301/10003068798800000` | `$0.586887/person-day` |
| 7 | Rescue `±10%` cliff (`rescueCaps`, `δ_p = 1/10`) | `.infeasible` | Farkas ray (active rows `[2, 3, 6, 8, 10, 12, 13, 17]`) |
| 8 | Full guardbanded resilient scale (`defaultBioOpSpec`, `resilientDepot`) | `1382970729661884051/2498262283685000000` | `$0.553573/person-day`, `x_j ≥ τ_j`, deployable `= true` |
| 9 | `0.1 kg` guardbanded depot sheet (`600.7 kg`) | `[63/2, 3439/10, 1439/10, 318/5, 0, 17/10, 161/10]` (`277229/500000`) | `$0.554458/person-day`, all 3 tiers `.verified`, clears unbuffered Sphere + `±5%` + `[0, 2000]` fiber |

---

## 4. Python Pipeline (`--emit-phase8-1`) & Day-1 Gate-3 Hardening

- Manual `__slots__` on `@dataclass(frozen=True)` `BioMargins` and `BioOpSpec` (`Python 3.9.7`), all Phase 8.1 constants immutable (`tuple`/`MappingProxyType`).
- Materialize-once (`_bio_seq` / `_bio_fracs`) across all Phase 8.1 Python entry points; exact `len` checks (`ValueError` on mismatch, zero silent padding).
- Single-pass `re.sub` template substitution on `LEAN_TEMPLATE_P8_1` with custom-CSV provenance banner.
- Python unit tests (`Phase8_1Tests` + `Phase8_1Pipeline`) testing import isolation (`BioOperational.lean`), list/tuple/generator equivalence, invalid guardbands, all 9 targets, and **7-file byte-identical witness regeneration**.

---

## 5. Verification Commands & Definition of Done

```powershell
Set-Location C:\Users\bryan\dev\robust-formulation-lean
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build                                         # 0 warnings, exit 0
lake env lean RobustFormulation/AxiomAudit.lean    # standard axioms only, 0 sorryAx/ofReduceBool/native_decide
lake env lean audits/phase-5/Phase5Attack.lean     # exit 0
lake env lean audits/phase-6/Phase6Attack.lean     # exit 1 (7 expected errors)
lake env lean audits/phase-7/Phase7Attack.lean     # exit 0
lake env lean audits/phase-8/Phase8Attack.lean     # exit 0
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py  # 0 skips
```

Verify **all 7 witness files** (`Witnesses.lean`..`Phase8_1Witnesses.lean`) regenerate byte-identically, `git diff <freeze_commit>..HEAD` on frozen Phases 1–8 + `SPEC.md` + `data/` + `audits/` is empty, `STATE.md < 60` lines, update `DECISIONS.md`, commit cleanly on local `main` (do **not** push), and hand back to Gemini for closeout audit.
