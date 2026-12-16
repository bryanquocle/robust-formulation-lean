# Phase 9 (`Option 9B — AllergenGraph`) Gate 3 Claude Code Remediation Handoff

- **Repository:** `C:\Users\bryan\dev\robust-formulation-lean` (branch `main`, local only, unpushed)
- **Freeze Baseline:** `40a4b7b`
- **Implementation Baseline:** `6ec640a`
- **Audit Baseline:** `26ab178` (`Phase9-Handoff.md` + `Phase9Attack.lean`)
- **Adjudication Authority:** `audits/phase-9/Phase9-Gemini-Adjudication.md` (15 findings: `P9-01`–`P9-12` + `P9-G01`–`P9-G03`)
- **Target Scope:** Implement all 15 accepted/modified/spec-gap/documentation remediations cleanly in Waves 1–6, preserving every Phase 1–8.1 historical theorem, benchmark, and frozen asset.

---

## 1. Governance, File Allowlist & Frozen Boundaries

### Permitted Files to Modify (ONLY these files may change)
1. `RobustFormulation/AllergenGraph.lean` *(keep **0 imports** — strictly enforced)*
2. `RobustFormulation/Phase9Witnesses.lean` *(ONLY via `python/allergen_verify.py --emit-phase9`)*
3. `RobustFormulation/Phase9Regressions.lean` *(add `namespace Phase9Gate3` theorems + B4 isolated paired control)*
4. `RobustFormulation/AxiomAudit.lean` *(append `#print axioms` entries for new Phase 9 Gate 3 theorems; never add `sorry` or non-standard axioms)*
5. `python/allergen_verify.py` *(stdlib-only)*
6. `python/test_allergen_verify.py`
7. `SPEC.md` *(narrow edits in `§13.3 B2`, `§13.3 B7`, and `§13.4` only, subject to Bryan's confirmation)*
8. `.github/workflows/ci.yml` *(update expected `AxiomAudit` theorem count only; preserve `--` comment-skipping banned-construct grep)*
9. `STATE.md` (`< 60` lines) & `DECISIONS.md` (append closeout entry)

### Strictly Forbidden (Do NOT Modify, Delete, Push, or Tag)
- All Phase 1–8.1 Lean modules (`SlabCore`, `Certificates`, `Checker`, `Types`, `FSISLimits`, `IngredientBox`, `BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `DairyStandardization`, `CpgLabeling`, `BiosecurityRation`, `BioOperational`), all Phase 1–8.1 `Witnesses` and `Regressions`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `data/*.csv`, `AGENTS.md`, `CLAUDE.md`, `CITATION.cff`, `.zenodo.json`, and `audits/**` (do **not** edit `Phase9Attack.lean`).
- **Git constraint:** `git diff 40a4b7b..HEAD` on all frozen files must remain empty (aside from the explicit permitted edits to `SPEC.md §13` and `audits/` docs from Gate 3). Do **not** `git push`, tag, or cut a Zenodo release.

### Historical Benchmark Invariance
- All `58` historical Phase 1–8.1 benchmarks (`Witnesses`..`Phase8_1Witnesses`) must regenerate **100% byte-identically**.
- Valid Phase 9 benchmarks `B1`, `B2`, `B3`, `B4` (preserved witness failing), `B5`, `B6`, and `B7` (`b7Dedicated`, `b7Milk`, `b7Walnut`) must retain their core mathematical targets; check `B4` rule clarity via added isolated paired controls in `Phase9Regressions.Phase9Gate3`.

---

## 2. Implementation Roadmap (Waves 1–6)

---

### Wave 1 — Python Dataclass Constructors, Iterator Materialization & Tier-3 Pinning (`P9-02`, `P9-08`, `P9-12`, Blocking)

**Target:** `python/allergen_verify.py`, `python/test_allergen_verify.py`

1. **Shared Cleaning Validator `_validate_cleaning(c)`:**
   - Extract `_validate_cleaning(c)` enforcing:
     - `isinstance(c, tuple)` (rejects bare `list` like `["wet_wash", ...]`).
     - Valid forms: `("none",)`, `("dry_brush",)`, `("dedicated",)`, or `("wet_wash", cleared, swab_below_lod)` where `len == 3`, `isinstance(swab_below_lod, bool)` (rejects `0`/`1`/strings), and `cleared` is a tuple validated via `_ag_allergens(cleared, "cleared")`.
   - Call `_validate_cleaning` in `wet_wash`, `Run.__post_init__`, `make_run`, `is_effective_wash`, `lean_cleaning`, and all run validators (`_runs`).
2. **`SKU.__post_init__` and `Run.__post_init__` Hardening (with `__slots__` preserved):**
   - Remember `SKU` and `Run` are `@dataclass(frozen=True)` with manual `__slots__`.
   - In `SKU.__post_init__`, enforce via `object.__setattr__` / direct checks:
     - `_text_ok(self.sku_id, "sku_id")`, `_text_ok(self.name, "sku_name")`, `isinstance(self.unknown, bool)`.
     - `_ag_allergens(self.direct, "direct")`, `_ag_allergens(self.supplier_cc, "supplier_cc")`, `_ag_allergens(self.free_from, "free_from")`.
     - `_ag_non_major(self.non_major)` (see Wave 3 `P9-10` screen; must return tuple of `_text_ok` strings).
   - In `Run.__post_init__`:
     - `_ag_int(self.run_id, "run_id")`, `_text_ok(self.line, "line")`, `_ag_int(self.position, "position")`, `_ag_int(self.rank, "rank")` (rejects `bool` and `< 0`).
     - `isinstance(self.sku, SKU)`, `_ag_allergens(self.label, "label")`, `_ag_allergens(self.pal, "pal")`.
     - `_validate_cleaning(self.cleaning)`.
     - `tuple(_ag_int(p, "parent") for p in _ag_seq(self.parents, "parents"))`.
   - Validate at boundaries too (`_runs`, `lean_sku`, `lean_run`, `lean_cleaning`) so bypassing `__init__` via `object.__new__` cannot trigger `KeyError`/`IndexError`/`AttributeError`—always `ValueError`.
3. **Materialize Iterables Once Everywhere (`P9-12`):**
   - Ensure `_ag_seq` is invoked **once** at the entry of `benchmarks(skus)`, `verify_benchmarks(skus)`, `sku_map(skus)`, `check_rework_graph_valid(runs)`, `check_schedule_inputs_valid(runs)`, `check_schedule_safe(runs)`, `evaluate_schedule(runs)`, `evaluate_schedule_with_antichain(max_washes, runs, K)`, `check_strict_dedicated_safe(runs)`, `check_designated_inputs(runs)`, `evaluate_designated_plant_schedule(runs)`, `check_nine_bit_line(xs)`, `greedy_wash_schedule(...)`, and `optimal_single_line_schedule(...)`. Passing single-use generators/iterators must behave identically to tuples.
4. **Tier-3 Frozen Schedule Validation & Emission Pin (`P9-12` Option B):**
   - Provide `check_frozen_allergen_schedule(runs) -> bool` and `evaluate_frozen_allergen_schedule(runs) -> str` in `allergen_verify.py` matching Lean's `checkFrozenAllergenSchedule` / `evaluateFrozenAllergenSchedule`:
     - Require every `r.sku` in `runs` to equal a member of `FROZEN_ALLERGEN_SKUS` (and bind `Line_A`/`Line_B` + Wave 4 `Line_B`/strict-dedicated rules).
   - In `benchmarks(skus)` / `verify_benchmarks(skus)`:
     - Accept caller `skus` (materialized once via `_ag_seq`), verify `len == 7` and `tuple(s.sku_id for s in skus) == ("SKU0", ..., "SKU6")` (plus check each `SKU` instance valid).
     - Add an explicit `check_is_frozen_catalog(skus) -> bool` helper (`tuple(skus) == FROZEN_ALLERGEN_SKUS`) used by frozen-tier verification; keep `canonical_provenance` printing `"CUSTOM CSV, differs from FROZEN_ALLERGEN_SKUS"` when caller passes custom non-canonical valid CSV, while guaranteeing fail-closed verification *before* opening `out_path` in `emit_phase9`.

---

### Wave 2 — Graph Causality, No-Duplicate Parents & Antichain Preconditions (`P9-01`, `P9-03`, `P9-G02`, `P9-G03`)

**Target:** `RobustFormulation/AllergenGraph.lean`, `python/allergen_verify.py`

1. **No Duplicate Rework Parents (`P9-G02`):**
   - In Lean (`ReworkGraphValid` / `checkReworkGraphValid`):
     - Require `r.reworkParents.Nodup` (decidably implemented via `List.Pairwise (· ≠ ·) r.reworkParents` or `noDupNat r.reworkParents`, proved `↔ r.reworkParents.Nodup`).
   - In Python (`check_rework_graph_valid` & `closure_aux`):
     - Enforce `len(set(r.parents)) == len(r.parents)` (returns `False` on duplicate parents).
     - Deduplicate / memoize `closure_aux` over visited `run_id`s in Python so valid diamond rework DAGs execute in linear time without redundant exponential list expansion.
2. **Same-Line Causal Rework Order (`P9-01`):**
   - Add Lean predicate & computable checker:
     ```lean
     def SameLineReworkCausal (runs : List ProductionRun) : Prop :=
       ∀ r ∈ runs, ∀ pid ∈ r.reworkParents, ∀ p,
         lookupRun runs pid = some p → p.line = r.line → p.position < r.position

     def checkSameLineReworkCausal (runs : List ProductionRun) : Bool :=
       runs.all fun r =>
         r.reworkParents.all fun pid =>
           match lookupRun runs pid with
           | some p => !(p.line == r.line) || decide (p.position < r.position)
           | none => true
     ```
     Prove `checkSameLineReworkCausal_iff` and include `checkSameLineReworkCausal runs` in `checkScheduleInputsValid` (`ReworkGraphValid` remains purely DAG/ID/Nodup structure, `checkScheduleInputsValid` combines `checkReworkGraphValid`, zero unknown closure, strict per-line positions, and `checkSameLineReworkCausal`—AND update `checkScheduleSafe` / `evaluateSchedule` spec docs).
   - Mirror `check_same_line_rework_causal` inside Python `check_schedule_inputs_valid`.
   - Cross-line rework `(p.line ≠ r.line)` stays explicitly permitted.
3. **Antichain Evaluator Single-Line & Antichain Validity Guards (`P9-03` Option A + `P9-G03`):**
   - Add Lean predicates/checkers:
     ```lean
     def SingleLine (runs : List ProductionRun) : Prop :=
       ∃ ln : String, ∀ r ∈ runs, r.line = ln

     def checkSingleLine (runs : List ProductionRun) : Bool :=
       match runs with
       | [] => true
       | r :: rest => rest.all (·.line == r.line)
     ```
     *(Prove `checkSingleLine_iff_SingleLine`.)*
   - Update `evaluateScheduleWithAntichain`:
     ```lean
     def evaluateScheduleWithAntichain
         (maxWashes : Nat) (runs : List ProductionRun) (K : List (List Allergen)) : AllergenVerdict :=
       if !checkScheduleInputsValid runs || !checkSingleLine runs || !checkAntichain K then
         .invalid
       else if checkAntichainCovered runs K && decide (maxWashes + 1 < K.length) then
         .infeasible
       else if checkScheduleSafe runs && decide (changeoverWashCount runs ≤ maxWashes) then
         .verified
       else
         .indeterminate
     ```
   - Strengthen `evaluateScheduleWithAntichain_infeasible_sound`:
     Prove that when `evaluateScheduleWithAntichain maxWashes runs K = .infeasible`, we have `SingleLine runs`, `Antichain K`, `AntichainCovered runs K`, `maxWashes + 1 < K.length`, AND for every `ln : String` and `sched : List ProductionRun` covering `K` on single line `ln` with `checkScheduleSafe sched = true`, `maxWashes < changeoverWashCount sched`. (And prove `.infeasible` vs `.verified` mutual exclusion on `runs`!)
   - Mirror `check_single_line` and `not check_antichain(K)` returning `"invalid"` in Python `evaluate_schedule_with_antichain`.
   - **Additive Multi-Line Lower Bound Theorem (`P9-03`):** Add theorem `multiline_antichain_wash_lower_bound` (no need to route it through `evaluateScheduleWithAntichain`): given a finite list of line names `lines : List String` (`lines.Nodup`) such that every `r ∈ sched` has `r.line ∈ lines` and `sched` safely covers antichain `K`, prove `K.length ≤ changeoverWashCount sched + lines.length` (i.e., at least `|K| - |lines|` washes total across all lines, via summing per-line `antichain_wash_lower_bound` over filtered `K` covered per line).

---

### Wave 3 — Label Consistency, `non_major_ingredients` Token Screening & Isolated `B4` Control (`P9-04`, `P9-09`, `P9-10`)

**Target:** `RobustFormulation/AllergenGraph.lean`, `RobustFormulation/Phase9Regressions.lean`, `python/allergen_verify.py`, `python/test_allergen_verify.py`, `SPEC.md §13.4`

1. **`LabelConsistent` in Lean & Python (`P9-04`):**
   - Define `LabelConsistent` and decidable `checkLabelConsistent`:
     ```lean
     def LabelConsistent (runs : List ProductionRun) (r : ProductionRun) : Prop :=
       Disjoint r.sku.freeFromClaims (r.declaredLabel ++ r.palDeclared) ∧
       Disjoint r.palDeclared (effectiveDirect runs r) ∧
       Subset (effectiveSupplierCC runs r) r.palDeclared

     def checkLabelConsistent (runs : List ProductionRun) (r : ProductionRun) : Bool :=
       disjoint r.sku.freeFromClaims (r.declaredLabel ++ r.palDeclared) &&
       disjoint r.palDeclared (effectiveDirect runs r) &&
       subset (effectiveSupplierCC runs r) r.palDeclared
     ```
   - Wire `checkLabelConsistent runs r` into `checkRunCompliant` / `RunCompliant`.
   - **CRITICAL INVARIANCE GUARD:** Keep `checkCrossContactSafe` (`st.unmitigatedResidue ⊆ effectiveDirect runs r` ∧ `freeFromClaims` disjoint from residual/belowLOD) **completely independent** of `r.declaredLabel` and `r.palDeclared` so:
     - `pal_does_not_excuse_cross_contact` still holds verbatim;
     - `label_declaration_does_not_excuse_residue` still holds verbatim;
     - Check every theorem in `AllergenGraph.lean` and `Phase9Regressions.lean` for `supplierCC`: note existing `b1..b7` witnesses all have `supplierCC = []`, `pal = []` (except `b5pal`, where `SKU0` fails `checkCrossContactSafe` AND `LabelConsistent`, so `.indeterminate` holds even stronger!). Check if any existing regression builds a passing run with non-empty `supplierCC` and `pal = []` and adjust only test cases if needed.
   - Mirror `check_label_consistent` in Python `check_run_compliant`.
2. **Bounded Exact-Token Screen on `non_major_ingredients` (`P9-10`):**
   - In Python `allergen_verify.py`, define `_ag_non_major(items) -> tuple`:
     - `_ag_seq` + `_text_ok(x, "non_major_ingredient")`.
     - Reject any item whose casefolded / `_` / `-` / space / `:` tokenized form matches any canonical category identifier (`milk`, `egg`, `fish`, `crustacean_shellfish`, `crustacean`, `shellfish`, `tree_nut`, `peanut`, `wheat`, `soybean`, `soy`, `soya`, `sesame`) or any of the 12 FDA Edition 5 tree-nut species (`almond`, `black_walnut`, `brazil_nut`, `california_walnut`, `cashew`, `filbert`, `hazelnut`, `filbert_hazelnut`, `heartnut`, `japanese_walnut`, `heartnut_japanese_walnut`, `macadamia`, `pecan`, `pine_nut`, `pistachio`, `walnut`).
     - Keep `"shredded_coconut"` (`SKU0`) **accepted** (coconut is NOT a `§ 343(w)` tree nut under FDA Ed. 5, `B6`).
     - Document explicitly in docstrings, CLI provenance comments, and `SPEC.md §13.4` that **protein derivatives** (e.g., `sodium_caseinate`, `whey`, `ovalbumin`, `tahini`), **FDA Seafood List** fish/crustacean species names, and **`21 U.S.C. § 321(qq)(2)(A)–(B)` highly refined oil / petition exemptions** are **NOT resolved** by static token matching and remain outside Phase 9's TCB.
3. **Isolated B4 Paired Control (`P9-09`):**
   - Preserve `b4Runs` as the historical `B4` witness (and add doc comment explaining both violated conjuncts: Rule `(i)`/`(ii)` undeclared `.sesame` on `Run 2`, plus Rule `(iii)` `freeFrom` sesame conflict on `Run 1` and `Run 2`).
   - Add an **isolated** B4 paired negative/positive control (`b4IsolatedFail` / `b4IsolatedPass`) in `Phase9Regressions.Phase9Gate3`:
     - Same 2-hop rework structure (`r0 [sesame] -> r1 [milk, sesame declared, freeFrom=[]] -> r2 [almond, freeFrom=[]]`), where `b4IsolatedFail` omits `.sesame` from `r2.declaredLabel` (returns `.indeterminate`, with `.sesame ∈ effectiveDirect ∧ .sesame ∉ r2.declaredLabel` ONLY) and `b4IsolatedPass` adds `.sesame` to `r2.declaredLabel` (returns `.verified`)! Also test the Python mirror in `test_allergen_verify.py`.

---

### Wave 4 — Strict Dedicated Integrity, Multi-Shift Chaining, Supplier-CC Equipment Carry-Over & Coverage (`P9-05`, `P9-06`, `P9-11`, `P9-G01`)

**Target:** `RobustFormulation/AllergenGraph.lean`, `python/allergen_verify.py`, `RobustFormulation/Phase9Regressions.lean`, `RobustFormulation/Phase9Witnesses.lean`

1. **Fix `runStateBefore` & `checkRunStrictDedicatedFree` (`P9-G01`):**
   - In Lean (`AllergenGraph.lean`):
     - `lineStateBeforeAux` must match **full record equality `x == r`** (`DecidableEq ProductionRun`), NOT `x.runId == r.runId`!
     - `checkRunStrictDedicatedFree runs r` must require `checkScheduleInputsValid runs && ...` AND `checkLineFrom runs LineState.empty (lineRuns runs r.line)` (or at minimum `checkScheduleInputsValid runs` + exact `x == r` match on `runs` so invalid schedules / unknown SKUs / forged runs NEVER return `true`). Also verify `st.possibleCrossContactResidue.isEmpty` once added (below).
     - Mirror identically in Python `run_state_before` (`x == r`) and `check_strict_dedicated_free` (`check_schedule_inputs_valid(runs) and st is not None ...`).
2. **Tier 2 & Tier 3 Enforce Strict Dedicated & `Line_B` Dedicated Policy (`P9-05`, pending Bryan confirmation):**
   - In Lean `AllergenGraph.lean`:
     - Define `checkLineBAllergenFree (runs : List ProductionRun) : Bool := runs.all fun r => !(r.line == "Line_B") || (effectiveDirect runs r == [] && effectiveSupplierCC runs r == [])`.
     - Update `checkDesignatedPlantSchedule runs` and `evaluateDesignatedPlantSchedule runs`:
       - Invalid inputs (`!checkDesignatedInputs runs`) → `.invalid`.
       - Check `checkStrictDedicatedSafe runs && checkLineBAllergenFree runs` → else `.indeterminate`.
     - Update Tier 3 `checkFrozenAllergenSchedule` / `evaluateFrozenAllergenSchedule` (in `Phase9Witnesses.lean` via `LEAN_TEMPLATE_P9`) identically!
     - Check `B7` (`b7Dedicated` has `SKU0` on `Line_B`, where `direct = []`, `supplierCC = []`, `.dedicatedLine` → stays `.verified`; `b7Milk` & `b7Walnut` run on `Line_A` → unaffected!).
     - Mirror in Python `check_designated_plant_schedule` / `evaluate_designated_plant_schedule` and `evaluate_frozen_allergen_schedule`.
3. **Explicit Multi-Shift State Chaining (`P9-05`):**
   - Add `finalLineState (runs : List ProductionRun) (st0 : LineState) (xs : List ProductionRun) : LineState` (mirroring `afterRun` across `stepCleaning`), parameterized `checkSingleLineFrom runs st0 xs`, `evaluateLineScheduleFrom runs st0 ln`, and prove:
     ```lean
     theorem line_concat_iff_continue (runs : List ProductionRun) (st0 : LineState)
         (xs ys : List ProductionRun) :
         checkLineFrom runs st0 (xs ++ ys) = true ↔
           checkLineFrom runs st0 xs = true ∧
           checkLineFrom runs (finalLineState runs st0 xs) ys = true
     ```
   - Mirror `final_line_state` and `evaluate_line_schedule_from` in Python. Document `LineState.empty` clean-start premise explicitly.
4. **`LineState.possibleCrossContactResidue` (`P9-06`, pending Bryan confirmation):**
   - Extend `LineState`:
     ```lean
     structure LineState where
       unmitigatedResidue : List Allergen
       possibleCrossContactResidue : List Allergen
       belowLODHistory : List Allergen
       exposedUnknown : Bool
     ```
   - Update `LineState.empty := ⟨[], [], [], false⟩`.
   - `stepCleaning st (.validatedWetWash cleared true)`:
     - Clears matched allergens from **both** `unmitigatedResidue` and `possibleCrossContactResidue`, appending cleared items from both into `belowLODHistory`!
     - `.none`, `.dryBrush`, `.dedicatedLine`, `.validatedWetWash _ false` preserve `possibleCrossContactResidue`.
   - `afterRun runs st r`: appends `effectiveSupplierCC runs r` into `possibleCrossContactResidue`.
   - `checkRunCompliant runs st r`:
     - Adds `Disjoint r.sku.freeFromClaims st.possibleCrossContactResidue` AND `Subset st.possibleCrossContactResidue r.palDeclared`.
     - Does **NOT** add `st.possibleCrossContactResidue` into `effectiveDirect` or `declaredLabel`!
   - Update `checkRunStrictDedicatedFree` to also require `st.possibleCrossContactResidue.isEmpty`.
   - Prove `dryBrush_preserves_possible_cc` and `unwashed_supplier_cc_blocks_free_from`. Update `EMPTY_STATE`, `step_cleaning`, `after_run`, `check_run_compliant` in Python.
5. **Catalog Coverage Helper & Startup Wash Documentation (`P9-11`):**
   - Keep `checkScheduleSafe [] = true` (required for `line_concat_iff_continue` base case).
   - Add `checkCoversCatalog (catalog : List AllergenSKU) (runs : List ProductionRun) : Bool := catalog.all fun s => runs.any fun r => r.sku == s` (plus `covers_catalog_b1..b3` checks and docstrings distinguishing slot-0 startup sanitation from inter-run changeover washes in `changeoverWashCount`).

---

### Wave 5 — Regulatory Clarity & Narrow `SPEC.md §13` Reconciliation (`P9-07`, `P9-10` Docs)

**Target:** `SPEC.md §13` (narrowly lines `~352`, `~359`, `~362` after Bryan confirmation), `RobustFormulation/AllergenGraph.lean`, `python/allergen_verify.py` (`LEAN_TEMPLATE_P9`)

1. **`SPEC.md §13.3 B2` (line `352`):** Change `"undeclared-walnut violation under 21 U.S.C. § 343(w)"` → `"cross-contact sanitation hazard under 21 CFR § 117.135(c)(2)(i)/(c)(3) (producing undeclared walnut carry-over if shipped uncleaned under 21 U.S.C. § 343(a)/(w))"`.
2. **`SPEC.md §13.3 B7` (line `359`):** Reconcile to: *"`SKU0` on dedicated `Line_B` satisfies both `checkScheduleSafe` (`21 CFR § 117.135`) and `checkStrictDedicatedSafe` (`belowLODHistory = []`, plus internal `Line_B` major-allergen-free policy). On shared `Line_A`, `SKU0` after **milk** + `< LOD` wet wash passes `checkScheduleSafe` (legally permissible sanitation under `§ 117.135`) while failing `checkStrictDedicatedFree` (`milk ∈ belowLODHistory`, failing conservative house `"dedicated free-from line"` policy); `Line_A` after **walnut** + `< LOD` wet wash fails `checkScheduleSafe` directly (`.indeterminate`, violating rule `(iii)` because `SKU0` claims `tree_nut`-free)."*
3. **`SPEC.md §13.4` (line `362`) & `LEAN_TEMPLATE_P9` (`python/allergen_verify.py:824–834`) & `AllergenGraph.lean` header docs:**
   - Clearly separate all **6 legal/epistemic levels**: `21 U.S.C. § 343(w)` (direct ingredients + rework declaration), `21 U.S.C. § 343(a)` (truthful labels / free-from / PAL), `21 CFR § 117.135(c)(2)/(3)` (preventive allergen cross-contact & sanitation), `21 CFR § 101.4(a)` (coconut ordinary ingredient naming), FDA Edition 5 Guidance Jan 2025 (12 tree nuts, voluntary PAL, coconut exclusion), and conservative internal plant policies (`Line_B` allergen-free & `< LOD` vs. `freeFromClaims`).
   - List explicit TCB exclusions: protein derivatives, `21 U.S.C. § 321(qq)(2)(A)–(B)` highly refined oil / petition exemptions, FDA Seafood List species lookup, clean-start equipment state unless `evaluateScheduleFrom` is chained, and `< LOD` rework concentration.

---

### Wave 6 — Regenerate Witnesses, Gate 3 Regressions, `AxiomAudit`, CI & Full Verification

1. Regenerate `RobustFormulation/Phase9Witnesses.lean` via `& "C:\Users\bryan\anaconda3\python.exe" python/allergen_verify.py --emit-phase9 RobustFormulation/Phase9Witnesses.lean` (do NOT hand-edit). Verify **all 8** witnesses regenerate cleanly and Phase 1–8.1 witnesses are **byte-identical** (`5d565cfb`, `141f3fbb`, `edbce171`, `e2ab8d82`, `d24db049`, `10e2d844`, `59b6c282`).
2. Add `namespace RobustFormulation.Phase9Gate3` in `RobustFormulation/Phase9Regressions.lean` covering kernel proofs for:
   - `P9-01`: same-line future rework → `.invalid`, cross-line rework allowed → `.verified`.
   - `P9-G02`: duplicate `reworkParents` → `.invalid`.
   - `P9-03` & `P9-G03`: multi-line antichain → `.invalid`, non-antichain `K` → `.invalid`, 2-line `multiline_antichain_wash_lower_bound` witness.
   - `P9-04`: `pal` matching `direct`, `pal` overlapping `freeFrom`, `label` overlapping `freeFrom`, missing `supplierCC` in `pal` → `.indeterminate`; valid `supplierCC` covered by `pal` → `.verified`; `pal_does_not_excuse_cross_contact` still holds independently.
   - `P9-05` & `P9-G01`: `Line_B` running `SKU5` rejected in Tier 2 & Tier 3 (`.indeterminate`), `line_concat_iff_continue` 2-shift witness, `forgedRun` & `b5Unknown` rejected by `checkRunStrictDedicatedFree` (`false`).
   - `P9-06`: unwashed `supplierCC` blocks downstream `freeFrom` and requires PAL (`.indeterminate`), cleared by passing wet wash into `belowLODHistory` (still blocks `freeFrom`, allows non-free-from without PAL).
   - `P9-09`: `b4IsolatedFail` (fails strictly on omitted `.sesame` label) vs `b4IsolatedPass` (`.verified`).
   - `P9-11`: `checkCoversCatalog` positive witness on `B1–B3`.
3. Update `RobustFormulation/AxiomAudit.lean` with `#print axioms` for every new public theorem in `AllergenGraph.lean` and `Phase9Regressions.Phase9Gate3`.
4. Update `.github/workflows/ci.yml` expected `AxiomAudit` theorem count to match the exact new count (`grep` must preserve `--` comment skipping, zero bare `sorry`/`admit`/`native_decide`/`ofReduceBool`).
5. Expand `python/test_allergen_verify.py` covering every Wave 1–4 requirement (direct `SKU`/`Run` attacks, bare list cleaning, `bool`/negative ints, generators across every API, duplicate `reworkParents` depth-15 DAG without blowup, Tier-3 frozen SKU checks, exact-token `non_major_ingredients` rejections + `shredded_coconut` allowed, `P9-G01` forged `Run`, `P9-03`/`P9-G03` verdicts, `P9-06` carry-over, `b4Isolated` control).

---

## 3. Expected `Phase9Attack.lean` Behavior Post-Remediation

Do **NOT** edit `audits/phase-9/Phase9Attack.lean`. After remediation, running `lake env lean audits/phase-9/Phase9Attack.lean` is expected to fail (`exit 1`) specifically on the blocked/fixed exploit theorems while any pure documentation-boundary demonstrations remain compilable only as bounded behavior:

| `Phase9Attack.lean` Line(s) | Theorem | Expected Post-Remediation Status | Reason |
|---|---|---|---|
| `15–21` | `p9_01_same_line_future_rework` | **FAILS (`exit 1`)** | `evaluateSchedule` now returns `.invalid` (same-line `position` causality check) |
| `27–33` | `p9_03_multiline_antichain_false_infeasible` | **FAILS (`exit 1`)** | `evaluateScheduleWithAntichain` now returns `.invalid` on multi-line runs |
| `38–48` | `p9_04_*` (`pal` / `label` / `freeFrom` contradictions) | **FAILS (`exit 1`)** | `checkLabelConsistent` rejects contradictory `pal`/`label`/`freeFrom` |
| `51–58` | `p9_05_designated_lineB_ignores_strict_policy` | **FAILS (`exit 1`)** | Tier 2/3 enforce `Line_B` allergen-free & strict dedicated rules (`.indeterminate`) |
| `61–67` | `p9_06_unwashed_supplier_cc_evades_residue` | **FAILS (`exit 1`)** | `possibleCrossContactResidue` blocks downstream `.freeFrom` (`.indeterminate`) |
| `72–79` | `p9_07_b2_actual_failure_is_cross_contact_sanitation` | **Still compiles** *(by design)* | Already proves rule `(i)` cross-contact cause; finding was doc/spec wording (`SPEC §13.3`) |
| `82–87` | `p9_09_b4_masks_label_with_free_from_failure` | **Still compiles** *(by design)* | `b4Runs` benchmark intentionally preserved; isolated B4 control added in `Phase9Gate3` |
| `92–97` | `p9_10_non_major_string_sodium_caseinate` | **Still compiles in Lean** *(TCB boundary)* | Lean treats `nonMajorIngredients : List String` opaquely; **Python** screens literal major tokens while documenting derivatives as TCB |
| `102–107` | `p9_11_empty_schedule_and_slot0_wash` | **Still compiles** *(by design)* | Intentional list-induction base case + documented startup-wash definition (`checkCoversCatalog` added) |

Verify that **every** Python exploit assertion in `Phase9-Handoff.md` (`P9-01`..`P9-08`, `P9-10` canonical tokens, `P9-12`) either raises `ValueError` or returns `.invalid`/`.indeterminate`/`False` cleanly as specified above!

---

## 4. Verification Checklist & Closeout Handback to Gemini

Before writing the Gate 3 closeout handoff for Gemini, run and report verbatim results for:
1. `lake build` (`0` warnings, `0` `sorry`).
2. `lake env lean RobustFormulation/AxiomAudit.lean` (`exit 0`, `{propext, Classical.choice, Quot.sound}` subsets only, exact total theorem count, `0` `sorryAx`).
3. Attack replays:
   - `Phase5Attack.lean` (`exit 0`)
   - `Phase6Attack.lean` (`exit 1`, exact `7` expected errors at lines `29, 36, 46, 58, 81, 114, 127`)
   - `Phase7Attack.lean` (`exit 0`)
   - `Phase8Attack.lean` (`exit 0`)
   - `Phase9Attack.lean` (fails ONLY on the remediated exploit theorems `p9_01`, `p9_03`, `p9_04`, `p9_05`, `p9_06`; verify exact failing lines cleanly and report why `p9_07`/`p9_09`/`p9_10`/`p9_11` remain compiling by design).
4. Python suites on Anaconda Python `3.9.7` / SciPy `1.7.1`:
   - `unittest python/test_allergen_verify.py` (`0` skips, all pass)
   - `unittest python/test_solve_and_emit.py` (`172/172`, `0` skips)
5. Witness double-regeneration check: `8/8` byte-identical, all Phase 1–8.1 hashes unchanged.
6. `0` import lines in `AllergenGraph.lean`, `0` forbidden tokens outside comments (`--`), empty `git diff` across all Phase 1–8.1 frozen files and `data/*.csv`, `STATE.md < 60` lines, and detailed `DECISIONS.md` entry before committing locally (no push).
