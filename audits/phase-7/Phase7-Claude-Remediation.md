# Phase 7 Gate 3: Claude Code Remediation Handoff

**Date:** 2026-12-15
**From:** Gemini (Independent Auditor & Architect)
**Baseline:** `d868e9d` (`Phase 7 Gate 3` audit commit on top of `6774419`)
**Adjudication Reference:** `audits/phase-7/Phase7-Gemini-Adjudication.md`
**Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, zero `sorry`/`admit`/`native_decide`/`ofReduceBool`, standard axioms only); Python `C:\Users\bryan\anaconda3\python.exe` (**Python `3.9.7`**, SciPy `1.7.1`)

---

## 1. Permitted vs. Frozen Files

- **MAY MODIFY:**
  - `RobustFormulation/CpgLabeling.lean`
  - `RobustFormulation/Phase7Witnesses.lean` (ONLY via `python python/solve_and_emit.py --emit-phase7 RobustFormulation/Phase7Witnesses.lean`)
  - `RobustFormulation/Phase7Regressions.lean`
  - `RobustFormulation/AxiomAudit.lean` (append `#print axioms` entries for new theorems)
  - `python/solve_and_emit.py` (Phase 7 functions & `LEAN_TEMPLATE_P7` ONLY)
  - `python/test_solve_and_emit.py` (add `Phase7Gate3` tests; keep existing test contracts intact)
  - `STATE.md`, `DECISIONS.md`
- **MUST PRESERVE UNTOUCHED (`git diff d868e9d HEAD` MUST BE EMPTY):**
  - `RobustFormulation/SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`
  - All Phase 1–6 modules (`BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `DairyStandardization`, `Witnesses`, `Phase4Witnesses`, `Phase5Witnesses`, `Phase6Witnesses`, `Phase2..6Regressions`)
  - All `data/*.csv`, `SPEC.md`, and all `audits/**` (`Phase7Attack.lean` and `Phase7-Handoff.md` stay immutable)
  - All **30 frozen benchmark rationals** (12 meat + 8 dairy + 10 CPG)
- **Constraint:** Commit all remediation work on **local `main`** (do **not** push to GitHub). Wait for Gemini closeout audit before closing Phase 7.

---

## 2. Prioritized Implementation Plan

### Track A — Blocking Correctness & Input Integrity *(Priority 1)*

#### Task A1 (`P7-01`, `P7-G02`): Strict Dimension & Interval-Arity Guards Across All Phase 7 Python Entry Points
- **Files:** `python/solve_and_emit.py`, `python/test_solve_and_emit.py`
- **Required Behavior:**
  1. Add a Phase 7 helper `cpg_interval_valid(iv) -> bool` checking `isinstance(iv, (tuple, list)) and len(iv) == 2 and unit_interval(iv)` (wrapping or guarding against non-2-tuples cleanly so 1-tuples never raise `IndexError` and 3-tuples never pass).
  2. Add strict structural helper `cpg_ingredient_shape_valid(s) -> bool`: `isinstance(s, CpgIngredient) and isinstance(s.role, str) and s.role in CPG_ROLES and isinstance(s.comp, (tuple, list)) and len(s.comp) == 7 and all(cpg_interval_valid(iv) for iv in s.comp) and cpg_interval_valid(s.residual) and cpg_interval_valid(s.sodium)`.
  3. Update **`cpg_line_valid(s)`**: return `False` immediately (no crash!) unless `cpg_ingredient_shape_valid(s)`. Preserve existing checks (`cpg_trim(s.name)`, `s.cost >= 0`, `s.sodium[1] <= s.residual[0]`, `all(a <= b ...)`, slab non-emptiness).
  4. Update **`cpg_slab(s)`**: raise `ValueError` if `len(s.comp) != 7` or any interval lacks length `2`.
  5. Update **`g_slab_upper(k, s)`, `g_slab_lower(k, s)`, `g_box_upper(k, s)`, `g_box_lower(k, s)`**: validate `len(k) == 7` (raising `ValueError` otherwise) and call `cpg_slab(s)` (so 7 coords are enforced before `slab_upper_vec` / `box_upper` `zip` loops). Do **not** touch Phase 5/6 helpers (`box_upper`, `slab_upper_vec`, etc.).
  6. Update **`nominal_cpg(s)`**: raise `ValueError` if `not (isinstance(s.nominal, (tuple, list)) and len(s.nominal) == 7)` or any `Fraction(v) < 0` or `Fraction(v) > 1` or `sum(s.nominal) > 1` or `not (isinstance(s.sodium_nom, (Fraction, int)) and 0 <= s.sodium_nom <= 1)`.
  7. Keep `check_cpg_batch`, `check_designated_cpg_batch`, `check_frozen_cpg_batch_sheet` returning `False` on invalid `comp`/`interval` lengths (and `build_cpg_lp` / `build_cpg_scale_lp` / `cpg_batch_failures` raising `ValueError`).
- **Expected Outcomes:**
  - `risky` sheet `[290.4, 17.3, 39.3, 28.8, 10.6, 111, 2.6]` with 8-coord salt or 6-coord inulin: `check_cpg_batch = False`, `check_designated_cpg_batch = False`, `check_frozen_cpg_batch_sheet = False`; `build_cpg_lp` & `build_cpg_scale_lp` raise `ValueError`.
  - True row `15` failure on `risky` with valid `FROZEN_CPG_INGREDIENTS` (`cpg_batch_failures == [15]`, adverse `miss` `[289.9, 17.8, 39.8, 28.3, 10.1, 111.5, 2.65]` giving `800056/250025 < 16/5`) preserved.
  - 1-element / 3-element intervals return `False` cleanly in `cpg_line_valid` (zero `IndexError`), 6-element `nominal_cpg` raises `ValueError`, 5- or 9-element `k` in `g_slab_upper`/`g_box_upper` raises `ValueError`.

#### Task A2 (`P7-04`, `P7-G01`): Single-Pass Template Substitution & Provenance Separation
- **Files:** `python/solve_and_emit.py`, `RobustFormulation/Phase7Witnesses.lean` (via `--emit-phase7`), `python/test_solve_and_emit.py`
- **Required Behavior:**
  1. Replace lines `3189-3193` (sequential `.replace(f"@@{k}@@", ...)` + naive `if "@@" in text`) with:
     - First find all `@@([a-z0-9_]+)@@` placeholders in `LEAN_TEMPLATE_P7` and assert every placeholder exists in `tok` and every `tok` key appears in `LEAN_TEMPLATE_P7`.
     - Perform **single-pass** substitution:
       `text = re.sub(r"@@([a-z0-9_]+)@@", lambda m: str(tok[m.group(1)]), LEAN_TEMPLATE_P7)`
     - Never scan substituted output for `@@`.
  2. Add a `provenance` token in `LEAN_TEMPLATE_P7` header:
     - When `tuple(ings) == FROZEN_CPG_INGREDIENTS`, `provenance` = `"data/cpg_bar_ingredients.csv"` (preserving canonical provenance wording cleanly).
     - When `tuple(ings) != FROZEN_CPG_INGREDIENTS`, set `provenance` = `f"{csv_path.name} (CUSTOM CSV — differs from FROZEN_CPG_INGREDIENTS; bars7 reflects caller inputs)"`, or emit a clear non-canonical banner so custom regenerated witnesses never impersonate `FROZEN_CPG_INGREDIENTS`.
- **Expected Outcomes:**
  - Replacing `rolled_oats` with `lot_@@nominal_float@@` OR `lot_@@foo@@` runs `run_pipeline_phase7` cleanly without rewriting or crashing, emitting `⟨"lot_@@nominal_float@@", ...⟩` and `⟨"lot_@@foo@@", ...⟩` literally.
  - Custom CSV emission clearly states custom provenance; canonical `CPG_CSV` emission regenerates `Phase7Witnesses.lean` byte-identically.

#### Task A3 (`P7-05`): Eliminate Live `__dict__` Alias on Frozen Python Profiles (**Python `3.9.7`**)
- **Files:** `python/solve_and_emit.py`, `python/test_solve_and_emit.py`
- **CRITICAL PYTHON 3.9.7 CONSTRAINT:** The repo runs Python `3.9.7`; `@dataclass(frozen=True, slots=True)` requires Python `3.10+` and will raise `TypeError`. Use **manual `__slots__`** inside `@dataclass(frozen=True)`:
  1. Add `__slots__ = ("name", "role", "comp", "residual", "sodium", "cost", "nominal", "residual_nom", "sodium_nom")` on `CpgIngredient`.
  2. Add `__slots__ = ("serving", "calories", "total_fat", "sat_fat", "fiber", "protein", "sodium_mg")` on `CpgLabel`.
  3. Add `__slots__ = ("label", "min_grain", "max_insol", "min_cocoa", "min_nut", "min_binder", "min_salt", "max_salt", "min_moisture", "max_moisture", "max_fat_claim_g", "min_high_fiber_g", "max_low_sodium_mg")` on `CpgLimits`.
  4. Verify `vars(DEFAULT_CPG_LABEL)`, `vars(DEFAULT_CPG_LIMITS)`, and `vars(FROZEN_CPG_INGREDIENTS[0])` raise `TypeError: vars() argument must have __dict__ attribute`, while `dataclasses.replace(...)` works identically.
  5. Do **not** weaken runtime performance or claim immunity against `setattr` monkey-patching of module globals — document in `DECISIONS.md` that `__slots__` eliminates live `__dict__` aliasing without claiming protection against arbitrary code execution.

---

### Track B — Regulatory Contract & Label Semantics *(Priority 2)*

#### Task B1 (`P7-02a`, `P7-02b`): Option A + Option B — Representative Rounding Checker & Diagnostic Case B1 Clarity
- **Files:** `RobustFormulation/CpgLabeling.lean`, `RobustFormulation/Phase7Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `python/solve_and_emit.py`, `RobustFormulation/Phase7Witnesses.lean` (header/comments only), `python/test_solve_and_emit.py`
- **Required Lean Additions (`RobustFormulation/CpgLabeling.lean`):**
  1. Add exact rational `21 CFR 101.9(c)` **half-up representative-rounding** predicates (verifying that representative per-serving quantity `v` rounds to declared value `d`):
     - `def cpgCaloriesMatchesRep (v d : Rat) : Bool` — `d = 0 ↔ (0 ≤ v ∧ v < 5)`; `d = 5 ↔ (5 ≤ v ∧ v < 15/2)`; `5 < d ∧ d < 50 ↔ (d - 5/2 ≤ v ∧ v < d + 5/2)`; `d = 50 ↔ (95/2 ≤ v ∧ v < 55)`; `50 < d ↔ (d - 5 ≤ v ∧ v < d + 5)`; constrained by `cpgCaloriesOnGrid d`.
     - `def cpgFatMatchesRep (v d : Rat) : Bool` — `cpgFatOnGrid d` ∧ `(d = 0 → 0 ≤ v ∧ v < 1/2)` ∧ `(d = 1/2 → 1/2 ≤ v ∧ v < 3/4)` ∧ `(1/2 < d ∧ d < 5 → d - 1/4 ≤ v ∧ v < d + 1/4)` ∧ `(d = 5 → 19/4 ≤ v ∧ v < 11/2)` ∧ `(5 < d → d - 1/2 ≤ v ∧ v < d + 1/2)`.
     - `def cpgGramMatchesRep (v d : Rat) : Bool` — `cpgGramOnGrid d` ∧ `(d = 0 → 0 ≤ v ∧ v < 1/2)` ∧ `(d = 1 → 1 ≤ v ∧ v < 3/2)` *(note: `[1/2, 1)` declares `"< 1 g"` text per `101.9(c)(6)`, not numerical `1`)* ∧ `(1 < d → d - 1/2 ≤ v ∧ v < d + 1/2)`.
     - `def cpgSodiumMatchesRep (v d : Rat) : Bool` — `cpgSodiumOnGrid d` ∧ `(d = 0 → 0 ≤ v ∧ v < 5)` ∧ `(d = 5 → 5 ≤ v ∧ v < 15/2)` ∧ `(5 < d ∧ d < 140 → d - 5/2 ≤ v ∧ v < d + 5/2)` ∧ `(d = 140 → 275/2 ≤ v ∧ v < 145)` ∧ `(140 < d → d - 5 ≤ v ∧ v < d + 5)`.
  2. Add `def checkCpgRepRounding (lbl : CpgLabel) (b : CpgBlend) (r : List CpgComp) (na : List Rat) : Bool` requiring `checkCpgLabelValid lbl`, all 6 nutrients (`kcal`, `totalFat`, `satFat`, `fiber`, `protein`, `sodiumMg`) per `lbl.servingG` matching their declared value (`1000 * lbl.servingG * gNaSum b na` for sodium mg), plus a `_sound` theorem unpacking all 6 rounding-interval invariants (`checkCpgRepRounding_sound`, `checkCpgRepRounding_implies_labelValid`).
  3. **Preserve `defaultCpgLabel`, `defaultCpgLimits`, and ALL 10 Phase 7 benchmark rationals completely unchanged!**
- **Required Python Mirror (`python/solve_and_emit.py`):**
  - Add `cpg_rep_rounding_failures(lbl: CpgLabel, ings, xs, comps, nas) -> list[str]` and `cpg_rep_rounding_valid(...) -> bool` matching Lean verbatim.
- **Required Regressions (`RobustFormulation/Phase7Regressions.lean`, namespace `Phase7Gate3`):**
  - `rep_rounding_default_false`: `checkCpgRepRounding defaultCpgLabel mix (nomsCpg.map (·.comp)) (nomsCpg.map (·.sodium)) = false`.
  - `rep_rounding_default_fail_list`: proves calories (`621319/5000` -> `120`), total fat (`57279/25000` -> `2.5`), and protein (`249817/62500` -> `4`) pass, while sat fat (`8202/15625` ≠ `1 g`), fiber (`35379/5000` ≠ `6 g`), and sodium (`11641/125` ≠ `120 mg`) fail.
  - `rep_rounding_truthful_panel`: `def repPanel : CpgLabel := ⟨40, 120, 5/2, 1/2, 7, 4, 95⟩` satisfies `checkCpgRepRounding repPanel mix (nomsCpg.map (·.comp)) (nomsCpg.map (·.sodium)) = true` (proving non-vacuity!).
  - `default_sodium_unreachable`: kernel-check `maxNaBound = 1037608/9939 ∧ maxNaBound < 235/2`.
  - `caseB1_rep_rounding_false`: `checkCpgRepRounding LcaseB1.label b1 (nomsCpg.map (·.comp)) (nomsCpg.map (·.sodium)) = false` (ensuring `declFiber = 0` diagnostic toggle cannot masquerade as a truthful `0 g` label).
- **Documentation (`CpgLabeling.lean` & `LEAN_TEMPLATE_P7`):**
  - Explicitly classify `defaultCpgLabel` / `Lcpg` as a synthetic **enforcement-tolerance challenge (`21 CFR 101.9(g)(4)-(5)`)** rather than a representative commercial Nutrition Facts declaration (`repPanel` vs `defaultCpgLabel`; noting `(g)(6)` cGMP reasonable deviations), and label `LcaseB1` (`declFiber = 0`) explicitly as a diagnostic LP toggle only.

#### Task B2 (`P7-03`, `P7-06`): RACC Scope, Nutrient Eligibility, PDCAAS & Disclosure Scope Documentation
- **Files:** `RobustFormulation/CpgLabeling.lean` (`defaultCpgLimits` & `cpgCompliant_disclosure_clear` docstrings + header), `LEAN_TEMPLATE_P7` header comments
- **Required Updates:**
  1. **`P7-03`:** State clearly that statutory claim checks (`High Fiber`, `Low Fat ≤ 3 g`, `Low Sodium ≤ 140 mg`) are modeled strictly for the **`40 g` grain-bar RACC (`21 CFR 101.12` Table 2)**; generic `servingG ≤ 30` scenarios do **not** implement the small-RACC per-50 g side-clauses (`21 CFR 101.61(b)(4)`, `101.62(b)(2)`).
  2. **`P7-06`:** State clearly beside the claims/docstrings:
     - `solubleFiber` / `insolubleFiber` are compositional slab fractions and do **not** verify FDA dietary fiber physiological-effect eligibility (`21 CFR 101.9(c)(6)(i)` & FDA *Questions and Answers on Dietary Fiber* enforcement discretion on inulin-type fructans and mixed plant cell wall fibers);
     - Atwater `[9, 9, 4, 4, 2, 0, 0]` assumes clean partition into digestible carbs vs soluble/insoluble fiber and excludes unmodeled sugar alcohols (`101.9(c)(1)(i)(C)`);
     - Class II protein assumes indigenous protein (`101.9(g)(3)-(4)`) and omits the `101.9(c)(7)` `< 20%` low-quality PDCAAS (`"not a significant source of protein"`) trigger;
     - `cpgCompliant_disclosure_clear` verifies total fat (`≤ 13 g`), sat fat (`≤ 4 g`), and sodium (`≤ 480 mg`) only; cholesterol (`≤ 60 mg` under `101.13(h)(1)`) is outside the model.

---

### Track C — API Hardening, Documentation & Regressions *(Priority 3)*

#### Task C1 (`P7-07a`, `P7-07b`): Strict CSV Schema & Unicode Control Hygiene
- **Files:** `python/solve_and_emit.py`, `RobustFormulation/CpgLabeling.lean` docstring on `cpgTrimName`, `python/test_solve_and_emit.py`
- **Required Updates:**
  1. In `validate_cpg_csv`:
     - Enforce exact permitted schema: every column in `CPG_HEADERS` must be present, and **only** `CPG_HEADERS` plus optional `"notes"` may appear in `names` (reject unknown extra headers with `ValueError`).
     - Reject surplus data cells in any row (`None in row`, i.e., extra comma-separated values beyond the header).
     - Reject any Unicode control or format character (`unicodedata.category(ch) in ("Cc", "Cf")`) and any invisible/separator-only identifier (`all(unicodedata.category(ch)[0] in ("C", "Z") for ch in name)`), blocking `\u200b` (zero-width space) and `\u0081` (C1 control) cleanly while preserving all valid existing identifiers.
  2. Document on `cpgTrimName` (`CpgLabeling.lean`) and `validate_cpg_csv` (`solve_and_emit.py`) the intentional boundary: Lean runtime `cpgTrimName` trims ASCII `Char.isWhitespace` (` `, `\t`, `\r`, `\n`) for kernel reducibility, whereas CSV ingestion enforces full Unicode `Cc`/`Cf`/invisible rejection and NFC duplicate detection.

#### Task C2 (`P7-08`, `P7-09`): Operational Sensitivity & Three-Tier Binding Clarification
- **Files:** `python/solve_and_emit.py` (`LEAN_TEMPLATE_P7`), `RobustFormulation/CpgLabeling.lean` (docstrings only)
- **Required Updates:**
  1. In `cpg_batch_sound` docstring (`LEAN_TEMPLATE_P7`): retain `batchWorstMass` (`800172/250025 g/bar`, `0.368 mg/bar` margin) and add the exact out-of-box displacement sensitivity: **`23/475 kg ≈ 48.421 g`** additional almond-butter shortfall (`48 g` passes, `49 g` crosses `< 16/5 g`), noting homogeneous mixing, calibration, and zero process loss remain trusted.
  2. Clarify `checkFrozenCpgBatchSheet` / `evaluateFrozenCpgBatchSheet` docstrings (`LEAN_TEMPLATE_P7`) that Tier 3 certifies *any valid `0.1 kg`-grid `500 kg` batch sheet over frozen `bars7`* (`Lcpg`, `defaultCpgScale`), rather than equality to the single vector `cpgBatchSheet`; and clarify `checkFrozenCpgBenchmark` binds `defaultCpgLimits` only.

#### Task C3: Full `Phase7Gate3` Regression & Python Suite
- Add namespace `RobustFormulation.Phase7Gate3` at the bottom of `RobustFormulation/Phase7Regressions.lean` (plus `#print axioms` in `RobustFormulation/AxiomAudit.lean`) covering:
  - `checkCpgRepRounding` negative controls (`defaultCpgLabel`, `LcaseB1.label` on `b1`), unreachable sodium proof, and positive non-vacuity `repPanel` witness (`<40, 120, 5/2, 1/2, 7, 4, 95>`);
  - `batch_protein_eq_23_475`: kernel-checked `under (23/475)` hits exact `16/5`, `under (48/1000) > 16/5`, `under (49/1000) < 16/5`.
- Add Python tests in `python/test_solve_and_emit.py` covering every Track A/B/C fix:
  - `P7-01` / `P7-G02`: 8-coord salt, 6-coord inulin, 1-/3-element intervals (no `IndexError`), 6-coord `nominal_cpg`, 5-/9-element `k` in `g_slab_upper`/`g_box_upper` (all blocked/raising as specified), plus preserved `[15]` failure on valid `risky`.
  - `P7-04` / `P7-G01`: full in-memory `run_pipeline_phase7` on `lot_@@nominal_float@@` and `lot_@@foo@@` preserving identifiers literally and marking custom provenance.
  - `P7-05`: `vars(DEFAULT_CPG_LABEL)` / `vars(DEFAULT_CPG_LIMITS)` / `vars(FROZEN_CPG_INGREDIENTS[0])` raise `TypeError` (`__slots__`), while `replace(...)` clones safely.
  - `P7-02a/b`: `cpg_rep_rounding_valid` False on `DEFAULT_CPG_LABEL` (`['sfat', 'fib', 'na']` fail) and Case B1, True on `repPanel`.
  - `P7-07a/b`: unknown CSV header (`notes,extra`), surplus data cell, `\u200b`-only name, and `\u0081` all raise `ValueError`.
  - Deterministic SHA-256 byte-identical regeneration across **all 5 witness files**.

---

## 3. Verification Commands & Closure Criteria (Must All Pass)

```powershell
Set-Location C:\Users\bryan\dev\robust-formulation-lean
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build                                         # expect 0 warnings, exit 0
lake env lean RobustFormulation/AxiomAudit.lean    # all theorems standard axioms only, 0 sorryAx/ofReduceBool/native_decide
lake env lean audits/phase-5/Phase5Attack.lean     # expect exit 0
lake env lean audits/phase-6/Phase6Attack.lean     # expect exit 1 (7 expected errors)
lake env lean audits/phase-7/Phase7Attack.lean     # expect exit 0 (Lean math truths preserved; Python exploits blocked in Python tests)
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py  # 0 skips
git diff d868e9d..HEAD -- RobustFormulation/SlabCore.lean RobustFormulation/Certificates.lean RobustFormulation/Checker.lean RobustFormulation/Types.lean SPEC.md data audits  # MUST BE EMPTY
```

Confirm all **30 benchmark rationals** (12 meat + 8 dairy + 10 CPG) remain preserved, regenerate `Phase7Witnesses.lean` via `--emit-phase7` (only authorized header/comment diffs + unchanged theorem values), confirm all 5 witness files regenerate byte-identically, keep `STATE.md` < 60 lines, update `DECISIONS.md`, commit on local `main` (do **not** push), and hand back to Gemini for Phase 7 closeout audit.
