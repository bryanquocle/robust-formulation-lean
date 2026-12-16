# Phase 9 Gate 3 (`P9-GATE3-R01`) Adjudication & Follow-Up Remediation Handoff

- **Repository:** `C:\Users\bryan\dev\robust-formulation-lean` (branch `main`, local only, unpushed)
- **Phase 9 Baseline Chain:** Freeze `40a4b7b` → Impl `6ec640a` → ChatGPT Audit `26ab178` → Gemini Adjudication `438ef22` → Gate 3 Remediation `74cfe1a`
- **Status:** **Phase 9 remains OPEN** pending narrow follow-up remediation for `P9-GATE3-R01` plus Bryan's approved `P9-07` / `P9-05` wording refinements, followed by final Gemini closeout verification.
- **Policy:** Governance & specification session only; no production Lean, Python, test, CSV, CI, `SPEC.md`, or prior audit files modified in this commit. Do not push, tag, or release.

---

## 1. Recorded User Policy Sign-Offs (Bryan Quoc Le, 2026-12-16)

1. **`P9-07` — Regulatory Wording & `B7` (`APPROVED WITH MODIFICATION`):**
   - Approved the three-part `B7` reconciliation:
     - Dedicated `Line_B` `SKU0` passes strict dedication.
     - `Line_A` milk followed by a passing validated wet wash satisfies the modeled schedule constraints (`checkScheduleSafe`) while failing strict dedication (`checkStrictDedicatedFree`).
     - `Line_A` walnut followed by a passing validated wet wash remains `.indeterminate` because `SKU0` asserts a `tree_nut`-free claim under the conservative zero-tolerance `belowLODHistory` policy.
   - **Mandatory refinements:**
     - Remove the remaining `B2` parenthetical automatically attributing unintended walnut carry-over to `21 U.S.C. § 343(a)/(w)`. FDA Final Guidance Edition 5 (Jan 2025, D.11) distinguishes unintended allergen cross-contact from statutory ingredient declaration requirements.
     - Use the approved wording (or verbatim equivalent):
       > *"Demonstrates that a nine-category allergen mask falsely accepts a zero-wash walnut-to-almond transition that the species-aware model rejects because of unmitigated modeled walnut residue. This represents a potential allergen cross-contact hazard relevant to 21 CFR §117.135(c)(2)(i) and (c)(3). Actual allergen transfer, product adulteration, and statutory misbranding determinations remain outside the formal model."*
     - Replace `"legally permissible sanitation"` (in `SPEC.md §13.3 B7`) with `"satisfies the modeled sanitation and cross-contact constraints"`.
2. **`P9-05` — Dedicated `Line_B` (`APPROVED`):**
   - Maintain the conservative internal plant policy in Tiers 2 and 3 prohibiting effective direct allergens and effective supplier cross-contact allergens on `Line_B`, regardless of whether `.dedicatedLine` is specified.
   - Preserve Tier 1 generic scheduling (`evaluateSchedule` remains line-policy agnostic).
   - Explicitly document this as internal plant policy and distinguish modeled schedule dedication from independently validated physical facility segregation.
3. **`P9-06` — Possible Equipment Cross-Contact Residue (`APPROVED WITH MODIFICATION`):**
   - Maintain `possibleCrossContactResidue` as a distinct epistemic state separated from intentional `effectiveDirect`, propagating across unwashed equipment, blocking `freeFromClaims`, and transferring to `belowLODHistory` under an applicable passing validated wet wash.
   - Remediate post-remediation finding `P9-GATE3-R01` below cleanly without weakening any existing safety guarantee.

---

## 2. Independent Reproduction & Adjudication of `P9-GATE3-R01`

### Summary
- **Finding:** `P9-GATE3-R01` — *Contradictory PAL obligations when possible exposure overlaps `effectiveDirect`.*
- **Disposition:** **ACCEPT — BLOCKING**
- **Severity:** High (Defect Class B — unsatisfiable Lean/Python compliance deadlock).
- **Exact Source Locations (`74cfe1a`):**
  - [RobustFormulation/AllergenGraph.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/AllergenGraph.lean#L556-L565): `LabelConsistent` / `checkLabelConsistent` (`DisjointSet r.palDeclared (effectiveDirect runs r)` AND `SubSet (effectiveSupplierCC runs r) r.palDeclared`).
  - [RobustFormulation/AllergenGraph.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/RobustFormulation/AllergenGraph.lean#L608-L627): `RunCompliant` / `checkRunCompliant` (`SubSet st.possibleCrossContactResidue r.palDeclared` AND `LabelConsistent runs r`).
  - [python/allergen_verify.py](file:///C:/Users/bryan/dev/robust-formulation-lean/python/allergen_verify.py#L587-L611): `check_label_consistent` & `check_run_compliant`.

### Independent Reproduction Results (Confirmed on `74cfe1a`)
Verified in both Python (`C:\Users\bryan\anaconda3\python.exe`) and the Lean 4 kernel (`lake env lean --stdin`):

1. **Case A — 2-Run Unwashed Equipment Carryover (ChatGPT scenario):**
   - `Run 0` on `Line_A`: `direct = []`, `supplierCC = [.sesame]`, `palDeclared = [.sesame]`.
   - `Run 1` on `Line_A` (`cleaningBefore = .none`): `SKU5` (`effectiveDirect` and `declaredLabel` both contain `.sesame`, `freeFromClaims = []`).
   - **Observed (`74cfe1a`):** Python returns `"indeterminate"` for both `pal=()` and `pal=('sesame',)`; Lean kernel proves `evaluateSchedule [r0, r1NoPal] = .indeterminate ∧ evaluateSchedule [r0, r1WithPal] = .indeterminate` (`decide +kernel`) **AND** universally proves `∀ pal : List Allergen, evaluateSchedule [r0, { r1NoPal with palDeclared := pal }] ≠ .verified`.
2. **Case B — Single-Run Direct + Supplier-CC BOM Overlap (Gemini extension):**
   - Single run on `Line_A`: SKU has `direct = [.sesame]`, `supplierCC = [.sesame]`, `declaredLabel = [.sesame]`.
   - **Observed (`74cfe1a`):** Deadlocks (`"indeterminate"` / `.indeterminate`) for both `pal = []` and `pal = [.sesame]`.
3. **Case C — Cross-Line Rework Overlap (Gemini extension):**
   - `Run 0` on `Line_A` (`supplierCC = [.sesame]`) reworked into `Run 1` on `Line_C` (`SKU5` with direct + declared `.sesame`).
   - **Observed (`74cfe1a`):** Deadlocks (`"indeterminate"` / `.indeterminate`) for both `pal = []` and `pal = [.sesame]`.

**Root Cause:** When an allergen `a` belongs to `effectiveDirect runs r` (and is therefore already required in `r.declaredLabel`), `LabelConsistent` forbids `a ∈ r.palDeclared`, while `LabelConsistent` (`effectiveSupplierCC`) and `RunCompliant` (`st.possibleCrossContactResidue`) unconditionally demand `a ∈ r.palDeclared`. For any run with overlap in `(effectiveSupplierCC runs r ++ st.possibleCrossContactResidue) ∩ effectiveDirect runs r`, no valid `palDeclared` exists.

### Architectural Evaluation: Option 1 (Scoped PAL) vs. Option 2 (Indeterminate Pending Hazard Assessment)

Let:
- `unresolvedSupplierCC runs r := setDiff (effectiveSupplierCC runs r) (effectiveDirect runs r)`
- `unresolvedPossibleExposure runs st r := setDiff (effectiveSupplierCC runs r ++ st.possibleCrossContactResidue) (effectiveDirect runs r)`

1. **Option 1 — Recommended Minimal Phase 9 Correction (`ADOPTED`):**
   - Retain the conservative internal plant PAL rule strictly on **unresolved** possible exposure:
     - `LabelConsistent`: require `SubSet (unresolvedSupplierCC runs r) r.palDeclared`, keeping `DisjointSet r.palDeclared (effectiveDirect runs r)` intact.
     - `RunCompliant`: require `SubSet (unresolvedPossibleExposure runs st r) r.palDeclared` (and `LabelConsistent`), while keeping `effectiveDirect`, `freeFromClaims` exclusions, `unknown` handling, `unmitigatedResidue` controls, and the PAL/label independence of `checkCrossContactSafe` 100% unchanged.
   - **Why Option 1 is right for Phase 9:** If `sesame` is already an intentional declared ingredient of `Run 1`, adding `"May contain sesame"` is redundant and inconsistent with direct labeling under FDA Edition 5 D.11–D.15. Conversely, any *non-direct* residual possible exposure (`unresolvedPossibleExposure`) continues to trigger free-from blocking and conservative internal PAL disclosure (or validated wet wash).
2. **Option 2 — Unconditional `.indeterminate` on Non-Empty `unresolvedPossibleExposure` Pending Documented Hazard Assessment (`DEFERRED TO PHASE 11 EvidenceCore`):**
   - **Why NOT Option 2 in Phase 9:** `AllergenGraph` has no representation of hazard-assessment dossiers, supplier preventive-control audits, or validated sanitation feasibility certificates. Rejecting every run with `unresolvedPossibleExposure ≠ []` as `.indeterminate` would make `supplierCC` impossible to include in any `.verified` schedule—defeating `P9-06` and conflating *"missing evidence"* (`EvidenceCore`) with *"unmitigated or unlabeled allergen risk"* (`AllergenGraph`).
   - Option 1 creates the exact clean formal hook (`unresolvedPossibleExposure`) that a future `EvidenceCore` phase can gate behind an external `HazardAssessmentRecord`, while explicit documentation states that a PAL statement alone never constitutes proof of adequate physical risk control under `21 CFR § 117.135`.

### Mandatory Epistemic Separation in Documentation
All updated docs must explicitly separate three distinct concepts:
1. **Voluntary FDA Precautionary Allergen Labeling (PAL):** Non-binding FDA Edition 5 (D.11–D.15); voluntary advisory text that must remain truthful (`21 U.S.C. § 343(a)`) and cannot replace `§ 343(w)` direct declarations or cGMP preventive controls.
2. **Conservative Internal Plant Labeling Policy:** Phase 9's scoped project requirement (`unresolvedPossibleExposure ⊆ palDeclared`, `Line_B` allergen-free rule, `< LOD` blocking `freeFromClaims`).
3. **Independent Hazard Assessment & Preventive Controls:** Actual determination of cross-contact likelihood, preventive control adequacy (`21 CFR § 117.135`), adulteration, or misbranding requires documented hazard assessment and physical validation outside the Lean kernel (and is explicitly not satisfied by a PAL statement alone).

---

## 3. Full Status of All 16 Findings on Commit `74cfe1a`

| ID | Summary | Status at `74cfe1a` | Action Needed |
|---|---|---|---|
| **P9-01** | Same-line `position` vs. rework DAG causality | Verified closed | None |
| **P9-02** | Python negative `rank`/`position` + `wet_wash` bool bypass | Verified closed | None |
| **P9-03** | Multi-line false `.infeasible` + `multiline_antichain_wash_lower_bound` | Verified closed | None |
| **P9-04** | `LabelConsistent` + PAL/label-independent `checkCrossContactSafe` | Needs `P9-GATE3-R01` scope fix | Scoped via R1 |
| **P9-05** | `Line_B` internal policy, strict dedicated in Tier 2/3, shift chaining | Functionally closed; needs segregation wording polish | Wording polish (R2) |
| **P9-06** | `possibleCrossContactResidue` carry-over state | Blocked by `P9-GATE3-R01` overlap deadlock + doc separation | R1 + R2 |
| **P9-07** | `SPEC §13.3 B2`/`B7` wording & legal levels | Needs removal of `§ 343(a)/(w)` B2 attribution & B7 phrase tweak | Exact edit (R2) |
| **P9-08** | Direct `SKU`/`Run` construction & shared `_validate_cleaning` | Verified closed | None |
| **P9-09** | `b4Runs` clarification + isolated B4 control | Verified closed | None |
| **P9-10** | Bounded `non_major_ingredients` token screen + TCB exclusions | Verified closed | None |
| **P9-11** | Empty-schedule vacuity + `checkCoversCatalog` + startup wash docs | Verified closed | None |
| **P9-12** | Single-pass iterators + Tier 3 pinned to `FROZEN_ALLERGEN_SKUS` | Verified closed | None |
| **P9-G01** | Whole-record `runStateBefore` + `checkRunStrictDedicatedFree` validity | Verified closed | None |
| **P9-G02** | `reworkParents.Nodup` + Python memoized/deduped closure | Verified closed | None |
| **P9-G03** | Non-antichain `K` returns `.invalid` in `evaluateScheduleWithAntichain` | Verified closed | None |
| **P9-GATE3-R01** | **PAL deadlock when possible exposure overlaps `effectiveDirect`** | **OPEN (Blocking)** | **Remediate (R1–R3)** |

*(Note: Gemini independently confirmed on `74cfe1a` that the two extra failures in `Phase9Attack.lean` lines `26` and `107` are intended consequences of `Line_B` enforcement, and `lake build` [68 jobs, 0 warnings], `AxiomAudit` [1236 theorems], `Phase5–9` attack replays, Python `56/56` + `172/172`, `8/8` byte-identical witnesses, and oracle `4 + 100` catalogs all passed.)*

---

## 4. Narrow Follow-Up Remediation Handoff for Claude Code

### Permitted & Forbidden Files
- **Permitted ONLY:** `RobustFormulation/AllergenGraph.lean` (`0` imports), `RobustFormulation/Phase9Witnesses.lean` (ONLY via `--emit-phase9`), `RobustFormulation/Phase9Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `python/allergen_verify.py`, `python/test_allergen_verify.py`, `SPEC.md` (`§13.3 B2/B7`, `§13.4` only), `.github/workflows/ci.yml` (`AxiomAudit` count only), `STATE.md` (`< 60` lines), `DECISIONS.md`.
- **Forbidden:** All Phase 1–8.1 modules/witnesses/regressions, `solve_and_emit.py`, `test_solve_and_emit.py`, `data/*.csv`, `AGENTS.md`, `CLAUDE.md`, `CITATION.cff`, `.zenodo.json`, and `audits/**` (`Phase9Attack.lean` stays untouched). Do NOT `git push`, tag, or release.

### Task R1 — Fix `P9-GATE3-R01` in Lean & Python
1. In `RobustFormulation/AllergenGraph.lean`:
   - Define:
     ```lean
     def unresolvedSupplierCC (runs : List ProductionRun) (r : ProductionRun) : List Allergen :=
       setDiff (effectiveSupplierCC runs r) (effectiveDirect runs r)

     def unresolvedPossibleExposure (runs : List ProductionRun) (st : LineState)
         (r : ProductionRun) : List Allergen :=
       setDiff (effectiveSupplierCC runs r ++ st.possibleCrossContactResidue) (effectiveDirect runs r)
     ```
   - Update `LabelConsistent` / `checkLabelConsistent` (`lines 556–565`) to replace `effectiveSupplierCC runs r` in the `palDeclared` subset clause with `unresolvedSupplierCC runs r`:
     ```lean
     SubSet (unresolvedSupplierCC runs r) r.palDeclared
     ```
   - Update `RunCompliant` / `checkRunCompliant` (`lines 608–627`) to require:
     ```lean
     SubSet (unresolvedPossibleExposure runs st r) r.palDeclared
     ```
     **Preserve the exact flat 7-conjunct conjunction structure of `RunCompliant`** so all existing tuple projections (`.1`, `.2.1`, `.2.2.2.1`, etc.) continue to compile without weakening any guarantee.
   - Prove a kernel theorem establishing non-deadlock / satisfiability (e.g., `runCompliant_pal_witness`): whenever `CrossContactSafe runs st r` holds, taking `{ r with declaredLabel := effectiveDirect runs r, palDeclared := unresolvedPossibleExposure runs st r }` satisfies `LabelConsistent` and `RunCompliant` whenever `effectiveDirect` and `declaredLabel` cover cleanly—or directly prove `labelConsistent_satisfiable` + `runCompliant_of_crossContactSafe` under `declaredLabel := r.declaredLabel ∪ ...` / canonical `{ declaredLabel := effectiveDirect runs r, palDeclared := unresolvedPossibleExposure runs st r }`.
2. In `python/allergen_verify.py` (`lines 587–611`):
   - Mirror `unresolved_supplier_cc(runs, r)` and `unresolved_possible_exposure(runs, st, r)` using `eff = effective_direct(runs, r)` (`tuple(a for a in ... if a not in eff)`), updating `check_label_consistent` and `check_run_compliant`.

### Task R2 — Apply Exact Wording Refinements (`P9-07`, `P9-05`, `P9-06`)
1. `SPEC.md:352` (`§13.3 B2`) AND `python/allergen_verify.py` (`LEAN_TEMPLATE_P9` docstring above `B2_nineBit_false_zero_wash_separation`) → regenerated `Phase9Witnesses.lean`:
   - Remove the `21 U.S.C. § 343(a)/(w)` attribution parenthetical and replace with Bryan's exact FDA Edition 5 D.11–aligned wording from §1.1 above.
2. `SPEC.md:359` (`§13.3 B7`):
   - Replace `"legally permissible sanitation under § 117.135"` with `"satisfies the modeled sanitation and cross-contact constraints"`.
   - Explicitly distinguish modeled `Line_B` schedule dedication from independently validated physical facility segregation.
3. `SPEC.md:362` (`§13.4`), `AllergenGraph.lean` header & docstrings (`LabelConsistent`, `RunCompliant`, `checkLineBAllergenFree`), `python/allergen_verify.py` header & `check_line_b_allergen_free`, and `LEAN_TEMPLATE_P9`:
   - Explicitly separate (a) voluntary FDA PAL (Edition 5 D.11–D.15), (b) conservative internal plant labeling policy (`unresolvedPossibleExposure ⊆ palDeclared`, zero-tolerance `freeFromClaims` vs `belowLODHistory`, `Line_B` allergen-free rule), and (c) independent hazard assessment & `21 CFR § 117.135` preventive controls—explicitly stating that PAL alone is NOT proof of adequate physical risk control and that physical transfer, facility segregation, adulteration, and statutory misbranding determinations lie outside the formal model.

### Task R3 — Permanent Regression Tests, Witness Regeneration, `AxiomAudit`, CI
1. Add permanent kernel-checked theorems in `RobustFormulation/Phase9Regressions.lean` (`namespace Phase9Gate3`) covering:
   - **Case A (2-run unwashed equipment carryover overlap):** `Run 0` (`Line_A`, `supplierCC=[.sesame]`, `pal=[.sesame]`) → unwashed `Run 1` (`Line_A`, `sku5` with direct+declared `.sesame`): `pal=[]` returns **`.verified`**, `pal=[.sesame]` returns **`.indeterminate`** (redundant PAL on direct allergen remains blocked).
   - **Case B (single-run BOM overlap):** single run (`direct=[.sesame]`, `supplierCC=[.sesame]`, `declaredLabel=[.sesame]`): `pal=[]` returns **`.verified`**, `pal=[.sesame]` returns **`.indeterminate`**.
   - **Case C (cross-line rework overlap):** `Run 0` (`Line_A`, `supplierCC=[.sesame]`) reworked into `Run 1` (`Line_C`, `sku5`): `pal=[]` returns **`.verified`**, `pal=[.sesame]` returns **`.indeterminate`**.
   - **Non-overlap control:** `Run 0` (`supplierCC=[.sesame]`) → unwashed `Run 1` (`direct=[.milk]` without sesame): `pal=[]` stays **`.indeterminate`**, `pal=[.sesame]` returns **`.verified`**, and `freeFromClaims=[.sesame]` stays **`.indeterminate`** regardless of `pal`.
   - **Mixed overlap control:** `Run 0` (`supplierCC=[.sesame, .peanut]`) → unwashed `Run 1` (`direct=[.milk, .sesame]`, declared `[.milk, .sesame]`, no peanut): `pal=[]` is **`.indeterminate`**, `pal=[.peanut]` is **`.verified`**, `pal=[.sesame, .peanut]` is **`.indeterminate`**.
   - Plus `runCompliant_pal_witness` / satisfiability proof.
2. Add corresponding Python tests in `python/test_allergen_verify.py` (`Gate3Engine`) matching Lean across Cases A/B/C, non-overlap, mixed overlap, and single-pass iterators.
3. Regenerate `RobustFormulation/Phase9Witnesses.lean` via `& "C:\Users\bryan\anaconda3\python.exe" python/allergen_verify.py --emit-phase9 RobustFormulation/Phase9Witnesses.lean`.
4. Append new `#print axioms` lines to `RobustFormulation/AxiomAudit.lean` and update the exact theorem count in `.github/workflows/ci.yml` (preserving the `--` comment-skipping grep and CI invariance).
5. Update `STATE.md` (`< 60` lines) and append a closeout entry to `DECISIONS.md`, commit locally on `main` (do NOT push, tag, or release), and request final Gemini Gate 3 closeout verification.

### Required Verification Commands
- `lake build` (`68` jobs, `0` warnings)
- `lake env lean RobustFormulation/AxiomAudit.lean` (standard axioms only, `0` `sorryAx` / `ofReduceBool` / `native_decide`)
- Attack replays: `Phase5` / `Phase7` / `Phase8` / `Phase8_1` (`exit 0`); `Phase6` (`exit 1`, `7` expected errors); `Phase9Attack.lean` (`exit 1`, matching expected lines `18, 26, 33, 43, 48, 53, 58, 70, 107`)
- Anaconda Python `unittest` (`test_allergen_verify.py` + `test_solve_and_emit.py` `172/172`, `0` skips)
- `8/8` byte-identical witness regeneration (Phase 1–8.1 SHA-256 prefixes unchanged)
- `0` imports in `AllergenGraph.lean`; empty `git diff 40a4b7b` across all frozen Phase 1–8.1 files, `data/*.csv`, and prior `audits/`.
