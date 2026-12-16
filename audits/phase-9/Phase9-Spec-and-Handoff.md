# Phase 9 Implementation Handoff for Claude Code (`Option 9B — AllergenGraph`)

**Date:** 2026-12-15
**Architect & Auditor:** Gemini
**Baseline:** `v0.8.1` (`ac1ff24`) + `52104de` + `26cb180` + Phase 9 spec-freeze commit on local `main`
**Contract:** `SPEC.md §13` & `data/allergen_skus.csv`
**Scope:** Standalone formally verified hierarchical FDA allergen cross-contact, rework-genealogy DAG, and Dilworth antichain wash-scheduling engine (`AllergenGraph`).
**Constraint:** Core Lean `v4.36.0` only (**zero Mathlib**, zero `sorry`, zero `admit`, zero `native_decide` / `ofReduceBool` outside Lean `--` comments, standard axioms `[propext, Classical.choice, Quot.sound]` subsets only). Standalone pure-stdlib Python `C:\Users\bryan\anaconda3\python.exe` (**Python `3.9.7`**, zero SciPy needed in `allergen_verify.py`; SciPy `1.7.1` available for the untouched Phase 1–8.1 suite). Do **not** push to GitHub.

---

## 1. Non-Negotiable Architectural Isolation & Baseline Rules

Phase 9 adds a **second independent discrete verification engine** alongside untouched Phases 1–8.1:
- `RobustFormulation/AllergenGraph.lean` must have **ZERO `import` lines** (pure core Lean `v4.36.0` `Init` only; zero imports of `SlabCore`, `Certificates`, `Checker`, `Types`, or any Phase 1–8.1 module; zero references to `FSISLimits`, `IngredientBox`, `DairyLimits`, `CpgLimits`, `BioLimits`, or `Witnesses`..`Phase8_1Witnesses`). Enforce this in `python/test_allergen_verify.py`.
- **ZERO edits** to:
  - `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`
  - All Phase 1–8.1 Lean modules (`BoxRobust`..`BioOperational`, `Witnesses`..`Phase8_1Witnesses`, `Phase2Regressions`..`Phase8_1Regressions`)
  - `python/solve_and_emit.py` and `python/test_solve_and_emit.py`
  - `SPEC.md` and `data/sausage_*.csv`, `data/dairy_streams.csv`, `data/cpg_bar_ingredients.csv`, `data/biosecurity_ration_stocks.csv`, `data/allergen_skus.csv`
  - `audits/phase-2/`..`audits/phase-8-1/`, and `audits/phase-9/Phase9-Spec-and-Handoff.md`
- **Permitted files to create/modify:**
  - NEW: `RobustFormulation/AllergenGraph.lean`
  - NEW: `RobustFormulation/Phase9Witnesses.lean` (emitted via `--emit-phase9 RobustFormulation/Phase9Witnesses.lean`)
  - NEW: `RobustFormulation/Phase9Regressions.lean`
  - NEW: `python/allergen_verify.py` (standalone stdlib Python)
  - NEW: `python/test_allergen_verify.py`
  - MODIFY: `RobustFormulation.lean` (add the 3 Phase 9 imports), `RobustFormulation/AxiomAudit.lean` (append `#print axioms` entries for Phase 9), `.github/workflows/ci.yml` (preserve the `--` comment-skipping banned-construct grep; update expected `AxiomAudit` count and add `python -m unittest python/test_allergen_verify.py`), `STATE.md` (`< 60` lines), `DECISIONS.md`.
- Preserve ALL **58 closed Phase 1–8.1 benchmarks** and ALL **7 existing witness files** byte-identically. Keep `.zenodo.json` and `CITATION.cff` untouched during implementation (release version bump happens only when cutting `v0.9.0`).

---

## 2. Exact Lean Module & Theorem Obligations

### Module 1: `RobustFormulation/AllergenGraph.lean` (Zero Imports)

1. **Verdict & Two-Level FDA Allergen Taxonomy (`21 U.S.C. § 343(w)` + FASTER Act + FDA Edition 5 Jan 2025):**
   - `inductive AllergenVerdict | verified | infeasible | indeterminate | invalid deriving Repr, DecidableEq, BEq`
   - `inductive AllergenCategory | milk | egg | fish | crustaceanShellfish | treeNut | peanut | wheat | soybean | sesame deriving Repr, DecidableEq, BEq` *(all 9 U.S. major categories)*
   - `inductive TreeNutSpecies | almond | blackWalnut | brazilNut | californiaWalnut | cashew | hazelnut | heartnut | macadamia | pecan | pineNut | pistachio | walnut deriving Repr, DecidableEq, BEq` *(exact 12 FDA Edition 5 recognized tree nuts; **coconut explicitly excluded**)*
   - `inductive FishSpecies | salmon | cod | pollock | tuna | tilapia deriving Repr, DecidableEq, BEq`
   - `inductive ShellfishSpecies | shrimp | crab | lobster | crawfish deriving Repr, DecidableEq, BEq`
   - `inductive Allergen | milk | egg | fish (s : FishSpecies) | crustaceanShellfish (s : ShellfishSpecies) | treeNut (s : TreeNutSpecies) | peanut | wheat | soybean | sesame deriving Repr, DecidableEq, BEq`
   - `def Allergen.category : Allergen → AllergenCategory`
   - `theorem treeNut_species_distinct : ∀ a b : TreeNutSpecies, a ≠ b → Allergen.treeNut a ≠ Allergen.treeNut b` (and symmetric theorems `fish_species_distinct`, `shellfish_species_distinct`).

2. **Decidable Finite-Set Algebra:**
   - `def SubSet (xs ys : List Allergen) : Prop := ∀ a ∈ xs, a ∈ ys`
   - `def checkSubSet (xs ys : List Allergen) : Bool := xs.all (fun a => decide (a ∈ ys))` + `checkSubSet_sound` & `checkSubSet_iff`
   - `def setUnion (xs ys : List Allergen) : List Allergen := xs ++ ys` (or deduped) + `mem_setUnion_iff : a ∈ setUnion xs ys ↔ a ∈ xs ∨ a ∈ ys`
   - `def setDiff (xs cleared : List Allergen) : List Allergen := xs.filter (fun a => !decide (a ∈ cleared))` + `mem_setDiff_iff : a ∈ setDiff xs cleared ↔ a ∈ xs ∧ a ∉ cleared`
   - `def DisjointSet (xs ys : List Allergen) : Prop := ∀ a ∈ xs, a ∉ ys`
   - `def checkDisjoint (xs ys : List Allergen) : Bool := xs.all (fun a => !decide (a ∈ ys))` + `checkDisjoint_sound` & `checkDisjoint_iff`
   - `def setSubset_refl`, `setSubset_trans`

3. **Epistemic Profiles, Equipment Line State & Cleaning Actions:**
   - `inductive AllergenProfile | declared (direct : List Allergen) (supplierCC : List Allergen) | unknown deriving Repr, DecidableEq`
   - `structure AllergenSKU where (id name : String) (profile : AllergenProfile) (nonMajorIngredients : List String) (freeFromClaims : List Allergen) deriving Repr, DecidableEq`
   - `inductive CleaningAction | none | dryBrush | validatedWetWash (cleared : List Allergen) (swabBelowLOD : Bool) | dedicatedLine deriving Repr, DecidableEq`
   - `def isEffectiveWash : CleaningAction → Bool` (`true` iff `.validatedWetWash _ true`)
   - `structure LineState where (unmitigatedResidue : List Allergen) (belowLODHistory : List Allergen) (exposedUnknown : Bool) deriving Repr, DecidableEq`
   - `def emptyLineState : LineState := ⟨[], [], false⟩`
   - `def stepCleaning (st : LineState) (act : CleaningAction) : LineState`:
     - `.none` | `.dryBrush` -> `st` (clears **nothing**!)
     - `.validatedWetWash cleared true` -> `{ st with unmitigatedResidue := setDiff st.unmitigatedResidue cleared, belowLODHistory := setUnion st.belowLODHistory (st.unmitigatedResidue.filter (· ∈ cleared)) }` (moves cleared allergens into `belowLODHistory`; never erases `belowLODHistory`; `exposedUnknown` remains unless cleared? Keep `exposedUnknown` sticky unless full unknown-free reset or prove unknown never enters valid runs first!)
     - `.validatedWetWash _ false` -> `st` (failed swab clears **nothing**!)
     - `.dedicatedLine` -> `st` (or requires initial `emptyLineState` with no prior incompatible exposure).
   - Prove `dryBrush_preserves_residue`, `failed_swab_preserves_residue`, and `belowLOD_not_neverExposed` (if `a ∈ st.unmitigatedResidue` and `a ∈ cleared`, then after `.validatedWetWash cleared true`, `a ∈ belowLODHistory`).

4. **Rework Genealogy DAG & Transitive Closure:**
   - `structure ReworkEdge where (parentRunId childRunId : Nat) deriving Repr, DecidableEq`
   - `structure ProductionRun where (runId : Nat) (line : String) (position : Nat) (sku : AllergenSKU) (declaredLabel : List Allergen) (palDeclared : List Allergen) (cleaningBefore : CleaningAction) (reworkParents : List Nat) (topoRank : Nat) deriving Repr, DecidableEq`
   - Define `ReworkGraphValid (runs : List ProductionRun) : Prop` & `checkReworkGraphValid (runs : List ProductionRun) : Bool` enforcing:
     - Distinct `runId`s across `runs`;
     - Every `pid ∈ r.reworkParents` resolves to an existing `p ∈ runs` with `p.topoRank < r.topoRank` (strict rank decreases backward, proving DAG acyclicity!).
   - Define inductive reachability `ReworkReachable (runs : List ProductionRun) : Nat → Nat → Prop` and prove **`acyclic_irrefl`** (`checkReworkGraphValid runs = true → ∀ id, ¬ ReworkReachable runs id id`).
   - Compute bottom-up (ordered by increasing `topoRank`, fuel/well-founded or bounded fold over sorted `runs`) `effectiveDirect`, `effectiveSupplierCC`, `effectiveUnknown`, proving **`rework_transitive_sound`**: if `p` reaches `r` via rework edges (`ReworkReachable`), then every `a` in `p`'s direct allergens is in `effectiveDirect runs r`, every `a` in `p`'s supplier CC is in `effectiveSupplierCC runs r`, and `p.sku.profile = .unknown` implies `effectiveUnknown runs r = true`.

5. **Line Scheduling, `21 CFR § 117.135` Compliance & Verdicts:**
   - Group runs by `line : String`, ordered strictly by increasing `position : Nat` (or require contiguous/strictly increasing `position` per line in `checkScheduleInputsValid`).
   - Define `RunCompliant` (per `SPEC.md §13.1`):
     1. `effectiveUnknown runs r = false` (`.unknown` lot fails closed, returning `.invalid` / `false`);
     2. `SubSet (effectiveDirect runs r) r.declaredLabel` (`21 CFR 117.135(c)(2)(ii)`);
     3. `SubSet stateBefore.unmitigatedResidue (effectiveDirect runs r)` (`21 CFR 117.135(c)(2)(i)`, **independent of `palDeclared`**!);
     4. `DisjointSet r.sku.freeFromClaims (effectiveDirect ++ effectiveSupplierCC ++ stateBefore.unmitigatedResidue ++ stateBefore.belowLODHistory)` (and no conflicting free-from claim against `< LOD` trace history);
     5. Clean state update after run `r`: `unmitigatedResidue := setUnion stateAfterCleaning.unmitigatedResidue (effectiveDirect runs r)`!
   - Define `ScheduleSafe (runs : List ProductionRun) : Prop`, `StrictDedicatedSafe (runs : List ProductionRun) : Prop` (additionally enforces `∀ r, r.cleaningBefore = .dedicatedLine → stateBefore.belowLODHistory = [] ∧ stateBefore.unmitigatedResidue = []`), `checkScheduleSafe`, `checkStrictDedicatedSafe`, `evaluateSchedule (runs : List ProductionRun) : AllergenVerdict` + `_verified_sound` + `_invalid_iff` + `pal_does_not_excuse_cross_contact`.

6. **Combinatorial Optimality (`Dilworth Antichain Lower Bound` & 9-Bit Separation):**
   - `def changeoverWashCount (runs : List ProductionRun) : Nat` (count runs where `isEffectiveWash r.cleaningBefore = true`).
   - `def Antichain (K : List (List Allergen)) : Prop`: pairwise incomparable (`∀ i j, i ≠ j → ¬ SubSet K[i] K[j]`).
   - `def checkAntichain (K : List (List Allergen)) : Bool` + `checkAntichain_sound`.
   - **`theorem no_wash_between_implies_subset`**: on a valid safe single-line schedule, if run `r₁` appears strictly before run `r₂` with zero intervening effective washes (`stepCleaning` never clears `r₁`'s direct allergens), then `SubSet r₁.direct r₂.direct`!
   - **`theorem antichain_wash_lower_bound`**: for ANY safe single-line schedule `sched` (valid distinct positions, non-unknown, valid DAG) covering an antichain `K` (`∀ s ∈ K, ∃ r ∈ sched, r.direct = s`), `changeoverWashCount sched ≥ K.length - 1`! *(Proves `0` washes impossible across all `6! = 720` permutations for `K₂`, and `≤ 1` wash impossible across all `7! = 5,040` permutations for `K₃`!)*
   - `def evaluateScheduleWithAntichain (maxWashes : Nat) (runs : List ProductionRun) (K : List (List Allergen)) : AllergenVerdict` + `evaluateScheduleWithAntichain_infeasible_sound` + `evaluateScheduleWithAntichain_verified_sound`.
   - `def nineBitCategoryMask (xs : List Allergen) : List AllergenCategory` & `theorem nineBit_false_zero_wash_separation` (category mask says `[SKU0, SKU1, SKU3, SKU2, SKU4, SKU5]` needs `0` washes while `evaluateSchedule` returns `.indeterminate`).

7. **Tier 1 & Tier 2 Wrappers:**
   - ASCII `allergenTrimName` (consistent with Phases 6–8.1), `checkAllergenNamesTrimmedDistinct`, `checkDesignatedPlantSchedule`, `evaluateDesignatedPlantSchedule` (binding canonical `"Line_A"` / `"Line_B"` lines, distinct non-blank SKU IDs/names, zero `.unknown` profiles) + `_sound`.

### Module 2 & 3: `Phase9Witnesses.lean` (via `python/allergen_verify.py --emit-phase9`) & `Phase9Regressions.lean`
- Emit `skus7` (`SKU0..SKU6` matching `data/allergen_skus.csv`), Tier 3 `checkFrozenAllergenSchedule` / `evaluateFrozenAllergenSchedule` + `_sound` / `_verified_sound`, and all **7 benchmarks (`B1`–`B7`)** kernel-checked (`decide +kernel`).
- Include adversarial regressions in `Phase9Regressions.lean` covering: cyclic rework `.invalid`, `.unknown` lot `.invalid`, `dryBrush` `.indeterminate`, failed swab `.indeterminate`, PAL `"May contain"` failing `.indeterminate`, 2-hop rework missing sesame `.indeterminate`, `antichain_wash_lower_bound` instantiated on `K₂` (`6!`) and `K₃` (`7!`), and dedicated-line vs `< LOD` washed-line separation (`B7`).

### Python Pipeline (`python/allergen_verify.py` & `python/test_allergen_verify.py`)
- Pure stdlib only (no SciPy/NumPy import!).
- Greedy DAG + poset chain-cover / antichain solver (`--emit-phase9`) + CLI `--validate-csv`.
- **Day-1 Gate 3 Hardening:** Manual `__slots__` on all `@dataclass(frozen=True)` records (`vars()` raises `TypeError`), tuple/MappingProxyType constants, `_ag_seq`/`_ag_int` rejecting `bool`/`str`/`bytes`/`None`/non-iterables, strict `validate_allergen_csv` (Unicode `Cc`/`Cf`/invisible/combining-only/NFC duplicates, rejecting `tree_nut:coconut` as major allergen), single-pass `re.sub` template substitution, pre-emit deploy/check assertions (fail-closed before opening `emit`), canonical CSV raw-text provenance banner, import-isolation test (`AllergenGraph.lean` has **zero imports**), zero banned constructs outside `--` comments, and byte-identical `Phase9Witnesses.lean` regeneration.

---

## 3. Verification Commands & Definition of Done

```powershell
Set-Location C:\Users\bryan\dev\robust-formulation-lean
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build                                         # 0 warnings, exit 0
lake env lean RobustFormulation/AxiomAudit.lean    # standard axioms only, 0 sorryAx/ofReduceBool/native_decide
lake env lean audits/phase-5/Phase5Attack.lean     # exit 0
lake env lean audits/phase-6/Phase6Attack.lean     # exit 1 (7 expected errors)
lake env lean audits/phase-7/Phase7Attack.lean     # exit 0
lake env lean audits/phase-8/Phase8Attack.lean     # exit 0
lake env lean audits/phase-8-1/Phase8_1Attack.lean # exit 0
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py   # 172/172 OK, 0 skips
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_allergen_verify.py  # 0 skips
```

Verify:
1. All **8 witness files** (`Witnesses.lean`..`Phase9Witnesses.lean`) regenerate byte-identically, with Phase 1–8.1 hashes completely unchanged.
2. `git diff <freeze_commit>..HEAD` on ALL Phase 1–8.1 Lean modules, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `SPEC.md`, `data/*.csv`, `.zenodo.json`, `CITATION.cff`, and existing `audits/**` is empty.
3. `.github/workflows/ci.yml` keeps its `--` comment-skipping grep and adds `test_allergen_verify.py` + updated `AxiomAudit` count.
4. `STATE.md < 60` lines; `DECISIONS.md` updated cleanly; committed on local `main` (do **not** push). Hand back to Gemini for Phase 9 closeout audit.
