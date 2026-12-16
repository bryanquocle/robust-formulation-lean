# `v0.9.0` Whole-Package Adversarial Audit — Claude Code Remediation Handoff

- **Repository:** `C:\Users\bryan\dev\robust-formulation-lean` (branch `main`, local only, unpushed)
- **Production Baseline:** `d4206014054163271e06cbf47fd2b36278d5dd17`
- **Audit Baseline:** `442d8b3822540c0f629ed8cb5e5cee1be0b111e1` (`audits/v0.9-whole-repo/WholeRepo-Handoff.md` + `WholeRepoAttack.lean`)
- **Adjudication Record:** `audits/v0.9-whole-repo/WholeRepo-Gemini-Adjudication.md`
- **Prerequisite:** Confirm Bryan's sign-off on **Decision 1 (`WR-09`)** and **Decision 2 (`WR-07`/`WR-G02`, default Option A)** before finalizing Group D and Group B custom-wrapper code.

---

## 1. Global Hard Invariants & Prohibited Shortcuts

- **Zero frozen Phase 1–8.1 production Lean modules may be modified** (`SlabCore`, `Certificates`, `Checker`, `Types`, `FSISLimits`, `IngredientBox`, `BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `DairyStandardization`, `CpgLabeling`, `BiosecurityRation`, `BioOperational`, `Phase2..8_1Regressions.lean`).
- **Zero `data/*.csv`, `AGENTS.md`, `CLAUDE.md`, `audits/**` edits.** `WholeRepoAttack.lean` and all historical `audits/phase-*/*Attack.lean` files MUST remain completely untouched!
- **Never edit release metadata (`CITATION.cff`, `.zenodo.json`, `README.md`, `REPRODUCIBILITY.md`), tag, push, or release** in this remediation pass (those belong strictly to post-closure Steps 5–6).
- **Zero `sorry`, `admit`, `native_decide`, `ofReduceBool`, custom `axiom`s, or Mathlib dependencies.** Every theorem must compile cleanly under `{propext, Classical.choice, Quot.sound}` subsets only.
- **Canonical witness invariance:** All `7/7` canonical Phase 1–8.1 witness modules (`Witnesses.lean`..`Phase8_1Witnesses.lean`) must keep **100% identical bytes and SHA-256 hashes**. `Phase9Witnesses.lean` changes intentionally ONLY on `WR-12` docstring + any custom/canonical helper comments, keeping all `B1–B7` benchmark theorems and outcomes intact.
- **Prohibited shortcuts:** Never change a theorem statement or weaken/delete a counterexample in `WholeRepoAttack.lean` or Python tests to make checks green; never hardcode an obsolete count without updating exact inventory checks cleanly.

---

## 2. Dependency-Ordered Remediation Groups (A → E)

---

### Group A — Release-Blocking Mathematical & Semantic Defects (`WR-01`, `WR-02`)

- **Permitted files ONLY:** `RobustFormulation/AllergenGraph.lean` (`0` imports), `RobustFormulation/Phase9Regressions.lean`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `python/allergen_verify.py`, `python/test_allergen_verify.py`.
- **Forbidden:** All frozen Phase 1–8.1 Lean modules.

#### A1. `WR-01` — Combined Line-Order + Cross-Line Rework Causality (`AllergenGraph.lean`, `allergen_verify.py`)
1. **Lean implementation (`AllergenGraph.lean`):**
   - Implement decidable combined topological peel `checkCombinedAcyclic (runs : List ProductionRun) : Bool` over the union graph of:
     - Same-line chronological precedence edges: for every `r, s ∈ runs`, if `r.line = s.line` and `r.position < s.position`, edge `r.runId → s.runId` (note: since per-line positions are strictly increasing under `checkPositionsIncreasing`, checking immediate line successors OR all `pos_r < pos_s` yields exact equivalence, and `∃ t : Nat → Nat` proves the full all-pairs relation cleanly).
     - Rework precedence edges: for every `r ∈ runs` and `pid ∈ r.reworkParents`, if `lookupRun runs pid = some p`, edge `p.runId → r.runId`.
   - Implement fuel-bounded Kahn topological rank assignment `combinedRanksAux` (fuel = `runs.length`) or inductive peel assigning integer timestamps `t : Nat → Nat`, and prove constructively:
     ```lean
     def CombinedCausalOrder (runs : List ProductionRun) : Prop :=
       ∃ t : Nat → Nat,
         (∀ r ∈ runs, ∀ pid ∈ r.reworkParents, ∀ p ∈ runs,
           lookupRun runs pid = some p → t p.runId < t r.runId) ∧
         (∀ u ∈ runs, ∀ v ∈ runs, u.line = v.line → u.position < v.position →
           t u.runId < t v.runId)

     theorem checkCombinedAcyclic_sound {runs : List ProductionRun}
         (hv : checkReworkGraphValid runs = true)
         (hp : runs.all (fun r => checkPositionsIncreasing (lineRuns runs r.line)) = true)
         (ha : checkCombinedAcyclic runs = true) :
         CombinedCausalOrder runs
     ```
     Plus impossibility corollary `combinedCausal_no_two_cycle` / `combinedCausal_no_cycle`.
   - Wire `checkCombinedAcyclic runs` into `checkScheduleInputsValid` (`AllergenGraph.lean:821–825`). Keep `SameLineReworkCausal` preserved as theorem/helper (now implied by `CombinedCausalOrder` when distinct IDs hold).
2. **Python parity (`python/allergen_verify.py`):**
   - Add `check_combined_acyclic(runs) -> bool` using identical Kahn peel / in-degree zero removal over `LineOrder ∪ ReworkEdge` and wire into `check_schedule_inputs_valid`.
3. **Unchanged guarantees:** Feasible cross-line interleavings (`A0 → B0 → B1 → A1`), cross-line rework without causal cycles, empty lists, and all `B1–B7` schedules remain valid (`.verified` where applicable).
4. **Regressions:** `Phase9Gate3` theorem & Python tests proving `back` (`WR-01` cycle) returns `.invalid` at Tiers 1–3, while an interleaved acyclic 2-line rework trace returns `.verified`.
5. **Recommended Commit Boundary:** Group A commit 1 (`WR-01` Lean + Python).

#### A2. `WR-02` — Exact LP Matrix Shape & Exact-Rational Mirror Hardening (`solve_and_emit.py`, `test_solve_and_emit.py`)
1. **Python implementation (`python/solve_and_emit.py`):**
   - Introduce `_lp_rat(v, label="value") -> Fraction`: accepts ONLY `Fraction` and non-`bool` `int` (or decide explicitly if finite exact `Decimal` is accepted—since all canonical solver paths pass `Fraction`/`int`, rejecting `bool`, `float`, and non-finite `Decimal`, plus converting finite `Decimal` or requiring exact `Fraction`/`int` uniformly solves mixed arithmetic cleanly; do **NOT** allow `float` anywhere in `LP`, `Certificate`, `dot`, `mat_vec`, `vec_mat`!). Validate every coerced field against `ValueError`.
   - Harden `LP.__post_init__` (with `__slots__` if appropriate or preserving dataclass fields `A`, `b`, `c`) and `_check_lp(lp)`:
     - Require `len(lp.A) == len(lp.b)` (reject ragged empty `A` when `b` non-empty!).
     - Require every row `row` in `lp.A` has `len(row) == len(lp.c)`.
     - Coerce `A`, `b`, `c` entries via `_lp_rat` into immutable nested `tuple`s (checking callers don't mutate them; update `__init__`/type annotations cleanly without breaking canonical tests).
   - Harden `Certificate.__post_init__` / `_check_cert(cert)` similarly via `_lp_rat` (`x`, `y`, `obj`).
   - Re-validate `lp` and `cert` inside `check_primal_dual` and `check_farkas_ineq` (catching `object.__new__(LP)` / unset attributes → `ValueError`) and verify exact vector lengths before `zip`.
2. **Unchanged guarantees:** All canonical solver LPs (`Witnesses`..`Phase8_1Witnesses`) construct exact rectangular `Fraction` `LP`s and exact `Certificate`s—`172/172` tests must pass with zero witness changes.
3. **Regressions (`test_solve_and_emit.py`):** Exact tests for `LP([[1.],[-1.]],[1,-1],[0])` float error, `[1 + Q(1,10**20), 1]` exact ray `False`, `LP([],[1],[0])` shape rejection (`ValueError` or `False` per contract, never `True`), ragged row rejection, `bool`/`float`/`Decimal('NaN')`/`Decimal('Inf')`/`object.__new__(LP)` raising `ValueError`.
4. **Recommended Commit Boundary:** Group A commit 2 (`WR-02` Python hardening).

---

### Group B — Emitter, Provenance & Benchmark Identity Integrity (`WR-05` + `WR-G01`, `WR-06`, `WR-07` + `WR-G02`, `WR-04`)

- **Permitted files ONLY:** `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, `python/allergen_verify.py`, `python/test_allergen_verify.py` (+ `Phase9Witnesses.lean` via `--emit-phase9` if touched alongside `WR-12`).
- **Forbidden:** Checked-in canonical Phases 1–8.1 `Witnesses*.lean` MUST remain 100% byte-identical (`git diff` empty when generated from canonical CSVs).

1. **`WR-05` + `WR-G01` (Single-Pass Templates & Honest Provenance across Phases 1–6):**
   - Replace the iterative `.replace(f"@@{k}@@", ...)` loops in Phase 5 (`S:1663–1669`) and Phase 6 (`S:2356–2362`) with one shared single-pass `_fill_template(template, tok)` (`re.sub(r"@@([a-z0-9_]+)@@", ...)`) enforcing `placeholders == set(tok)`.
   - Parameterize `LEAN_TEMPLATE` (Phases 1–3), `LEAN_TEMPLATE_P4`, `LEAN_TEMPLATE_P5`, and `LEAN_TEMPLATE_P6` with exact canonical-vs-custom `provenance` checks (matching Phase 8.1 `P81-04` and Phase 9 `canonical_provenance`: raw text == canonical CSV text AND parsed tuple == `FROZEN_*` → exact original canonical banner string so canonical files stay **100% byte-identical**; else explicit `CUSTOM CSV` banner!). Escape literal `{}` safely if `.format` remains in Phases 1–4, or migrate Phases 1–4 to safe `re.sub` cleanly while verifying byte-identity against all existing SHA-256s.
2. **`WR-06` (Safe Doc Comments in `allergen_verify.py`):**
   - Add `_lean_doc_safe(s: str) -> str` for `sku_defs` docstrings (`P:1438`) and provenance lines (`/-`, `-/`, `--`, `` ` ``, control/newline sanitization), keeping `lean_sku(s)` exact string literals untouched and canonical `Phase9Witnesses.lean` comments unchanged.
3. **`WR-07` + `WR-G02` (Custom vs. Canonical Tier 3 Binding per Bryan Decision 2):**
   - **If Bryan approves Option A:** In `allergen_verify.py` (`render_witnesses` / `LEAN_TEMPLATE_P9`), on canonical CSV keep output **100% identical**; on non-canonical CSV emit an independent `canonicalSkus7` matching `FROZEN_ALLERGEN_SKUS`, bind `checkFrozenAllergenSchedule`/`evaluateFrozenAllergenSchedule` to `canonicalSkus7` (matching Python `.invalid` on renamed used SKUs!), and emit `checkCustomAllergenSchedule`/`evaluateCustomAllergenSchedule` over `skus7`. Apply analogous canonical-vs-custom separation to Phases 6–8.1 custom-emitted templates in `solve_and_emit.py` (`WR-G02`: canonical emissions stay byte-identical; custom emissions bind `Frozen*` to independent canonical constants or separate `Custom*`).
   - **If Bryan selects Option B:** Omit `Frozen*` symbols completely on custom CSV emissions and emit `Custom*` symbols instead, keeping canonical CSV emissions byte-identical.
4. **`WR-04` (Atomic Multi-Output CLI & Complete `--validate-csv`):**
   - In `solve_and_emit.py` `main()`:
     - Collect all requested `(csv_path, validator_fn)` pairs from active flags and run CSV validation on ALL of them when `--validate-csv` is set (fail non-zero if any fails).
     - Reject duplicate output destination paths (`len(set(p.resolve() for p in targets)) != len(targets)`).
     - Compute and verify ALL requested Lean outputs in memory (`render_*`) BEFORE opening/writing ANY file on disk. Only after every pipeline succeeds cleanly, write all staged outputs.
5. **Regressions:**
   - Custom `sample_@@...@@` across Phases 5–9 (`WR-05` + `WR-G01`); `trial/-lot` compiles cleanly under `lake env lean` (`WR-06`); custom `SKU1` rename fails generated Lean Tier 3 while custom `SKU6` rename lets `b1Runs` pass and `b3Opt` fail (`WR-07` + `WR-G02`); multi-emit downstream `NaN` failure preserves pre-existing `--emit` bytes (`WR-04`).
6. **Recommended Commit Boundary:** Group B commit (`WR-04`, `WR-05`+`G01`, `WR-06`, `WR-07`+`G02`).

---

### Group C — Python API Consistency (`WR-03` + `WR-G03`, `WR-13`)

- **Permitted files ONLY:** `python/solve_and_emit.py`, `python/test_solve_and_emit.py`.
- **Forbidden:** All Lean files & CSVs.

1. **`WR-03` + `WR-G03` (Single-Pass Materialization in Phases 5, 6, 7):**
   - Extract `_seq(v, label="sequence") -> tuple` (rejecting `None`, `str`, `bytes`, `bytearray`, `dict`, `MappingProxyType`, non-iterables) and call it once at the start of every Phase 5, 6, and 7 validator, failure diagnostic, and frozen check (`plant_inputs_valid`, `plant_batch_failures`, `check_plant_batch`, `dairy_batch_inputs_valid`, `dairy_batch_failures`, `check_dairy_batch`, `check_designated_dairy_batch`, `check_frozen_dairy_silo_sheet`, and all Phase 7 `cpg_*` counterparts).
2. **`WR-13` (Immutable Constants in `solve_and_emit.py`):**
   - Convert all 8 mutable uppercase globals (`VALID_ROLES`, `VALID_PROTEIN_GROUPS` → `frozenset`; `REQUIRED_HEADERS`, `DEFAULT_TAUS`, `BATCH_5B1`, `BATCH_5B2` → `tuple`; `LEAN_ROLE`, `CASE_C_PROTEIN_MIN` → `MappingProxyType`).
   - Update existing list concatenations in `test_solve_and_emit.py` (`lines 506, 599, 603, 617, 624`) to `list(se.BATCH_5B1) + ...` / `list(T) + ...`.
3. **Regressions:** Generator equivalence tests across Phases 5–7 diagnostics & frozen checks (`WR-03` + `WR-G03`); immutability assertions (`TypeError` on `DEFAULT_TAUS[0] = ...`, `BATCH_5B1.append(...)`, etc.) and explicit-vs-default `taus` separation (`WR-13`).
4. **Recommended Commit Boundary:** Group C commit (`WR-03`+`G03`, `WR-13`).

---

### Group D — Phase 9 Planner, Label Policy & Wording (`WR-08`, `WR-09`, `WR-12`)

- **Permitted files ONLY:** `RobustFormulation/AllergenGraph.lean` (`0` imports), `RobustFormulation/Phase9Witnesses.lean` (via `--emit-phase9` only), `RobustFormulation/Phase9Regressions.lean`, `python/allergen_verify.py`, `python/test_allergen_verify.py`, `SPEC.md` (`§13` only if Decision 1 requires `declaredLabel = effectiveDirect` clarification).

1. **`WR-08` (Planner `palDeclared` Construction):**
   - Update `greedy_wash_schedule` in `allergen_verify.py` to track `poss` (`possible_cc`) alongside `residue`. Wash whenever `not subset(residue, s.direct)` OR `free_from` collides with present `residue` / `poss` (washing out incompatible `poss` cleanly when safe, while keeping `below_lod` history tracking checked downstream). Assign `pal = tuple(dict.fromkeys(a for a in (s.supplier_cc + poss_after_wash) if a not in s.direct))`.
   - Document on `optimal_single_line_schedule` that returning `None` means no heuristic single-line wash schedule was found (distinct from Lean's proven `.infeasible`).
2. **`WR-09` (Label Consistency — Execute per Bryan Decision 1):**
   - Enforce `DisjointSet r.declaredLabel r.palDeclared` in `LabelConsistent` / `checkLabelConsistent` (`AllergenGraph.lean`) and Python `check_label_consistent` (`allergen_verify.py`).
   - If Bryan also approves banning unmodeled extra direct declarations (`SetEq r.declaredLabel (effectiveDirect runs r)` / `SubSet r.declaredLabel (effectiveDirect runs r)`), add that conjunct cleanly inside `LabelConsistent`; verify `runCompliant_pal_witness` and `B1–B7` + `Phase9Gate3` still compile cleanly and `CrossContactSafe` remains 100% independent of `declaredLabel` / `palDeclared`.
3. **`WR-12` (`B7` Milk Docstring Precision):**
   - Update `python/allergen_verify.py:1389` (`LEAN_TEMPLATE_P9` docstring above `b7Milk`) from `"safe under 21 CFR § 117.135"` → `"passes the modeled schedule checks under the stated wash assumptions"`, preserving the `below-LOD` dedicated failure clause.
4. **Regressions:** `WR-08` single oats SKU with `supplier_cc=('sesame',)` returns `0`-wash schedule verified at Tier 2; `WR-09` (`SKU0` on `Line_B` with `label=[.milk], pal=[.milk]`) returns `.indeterminate` in Lean & Python; `WR-12` Python test verifies updated docstring & zero occurrences of `"safe under 21 CFR"`.
5. **Regressions + Witness Regen:** Run `python/allergen_verify.py --emit-phase9 RobustFormulation/Phase9Witnesses.lean`.
6. **Recommended Commit Boundary:** Group D commit (`WR-08`, `WR-09`, `WR-12`, regenerated `Phase9Witnesses.lean`).

---

### Group E — CI, Formal Audit Completeness & Historical Replays (`WR-10`, `WR-11`)

- **Permitted files ONLY:** `RobustFormulation/AxiomAudit.lean`, `.github/workflows/ci.yml`, new small verification scripts under `scripts/` (e.g., `scripts/ci_audit.py`, `scripts/verify_axioms.lean` or standalone stdin/Lean check), `python/test_*` CI tests if desired.
- **Forbidden:** Any `audits/**` file or production theorem changes.

1. **`WR-10` (Complete `AxiomAudit.lean` + Lean Environment CI Verification):**
   - Append ALL `84` missing public theorems identified in `WholeRepo-Gemini-Adjudication.md` (and all newly added Group A/D theorems) to `RobustFormulation/AxiomAudit.lean` (keeping zero duplicates and zero stale names).
   - Add a CI step running a Lean metaprogramming verifier that inspects `getEnv` directly via `collectAxioms` + `findDeclarationRanges?` and fails unless:
     1. Zero `ConstantInfo.axiomInfo` declarations exist under `RobustFormulation.*`.
     2. Every `thmInfo` in `RobustFormulation.*` (all `2,200+`, including compiler-generated lemmas and `Prop` fields) uses ONLY `{propext, Classical.choice, Quot.sound}`.
     3. The set of explicit source-located public theorems under `RobustFormulation.*` equals the exact set of `#print axioms <name>` declarations in `AxiomAudit.lean`, with **zero** omissions, **zero** duplicates, and **zero** stale entries (independent of hardcoded total integers!).
2. **`WR-11` (Lexer-Aware Banned-Construct Scanner & Full Attack Manifest Replay):**
   - Replace the naive line `grep` in `.github/workflows/ci.yml:42–46` with a recursive Python Lean-lexer scanner over `RobustFormulation.lean` + `RobustFormulation/**/*.lean` that strips `--` line comments, nested `/- ... -/` block comments, and `"..."` strings cleanly, failing on any code occurrence of `sorry`, `admit`, `native_decide`, `ofReduceBool`, or `trustCompiler`. Test false-positive immunity (`-- sorry`, `def x := "sorry"`) and true-positive detection (`/- a -/ sorry`, nested/subdirectory `sorry`).
   - Add an attack-manifest verifier run by CI covering all 9 attack files (`Phase2`, `Phase4`, `Phase5`, `Phase6`, `Phase7`, `Phase8`, `Phase8-1`, `Phase9`, `WholeRepoAttack`) checking exact exit code AND exact pinned failing lines (`Phase2`: `43,44,46`; `Phase4`: `7,8,13`; `Phase6`: `29,36,46,58,81,114,127`; `Phase9`: `18,26,33,43,48,53,58,70,107`; `WholeRepoAttack`: exact lines flipped by `WR-01`/`WR-09`, while `Phase5`/`7`/`8`/`8-1` exit `0`). **Never edit any attack file.**
3. **Update Governance:** Update `STATE.md` (`< 60` lines) and append closeout implementation summary to `DECISIONS.md` explaining exact before-and-after theorem/test/hash counts (`Phase9Witnesses` SHA-256 intentionally changed ONLY due to `WR-12`; all Phases 1–8.1 hashes unchanged).
4. **Recommended Commit Boundary:** Group E commit (`WR-10`, `WR-11`, `STATE.md`, `DECISIONS.md`).

---

## 3. Mandatory Post-Remediation Release Gate (6-Step Sequence)

No release metadata editing, tagging, pushing, or Zenodo archiving happens during remediation. Release proceeds ONLY along this gate:
1. **Bryan resolves outstanding policy decisions:** `WR-09` (`declaredLabel` vs. `palDeclared` + extra direct claims) and `WR-07`/`WR-G02` (Option A vs. Option B for custom CSV outputs).
2. **Claude implements Groups A–E** in focused local commits on `main` (without touching frozen Phase 1–8.1 Lean files, CSVs, `audits/**`, or release metadata).
3. **Gemini independently verifies** full implementation, `2,200+` `collectAxioms` coverage, regression controls, witness determinism, and attack manifest.
4. **ChatGPT performs independent closure audit** against all `WR-01`–`WR-13` (+ `WR-G01`–`WR-G03`) targets.
5. **Bryan explicitly authorizes release preparation.**
6. **Release execution (separate authorization):** Update `README.md`, `REPRODUCIBILITY.md` (`v0.9.0` + full 8-witness & 6-CSV SHA-256 manifest), `CITATION.cff` (version `0.9.0`, DOI `10.5281/zenodo.25260307`), `.zenodo.json`, push `main`, verify green GitHub Actions CI, tag `v0.9.0`, and deposit new Zenodo version.

### Mandatory Closure-Gate Checklist (All 12 Criteria Must Pass)
- [ ] Clean `lake build` (`0` warnings, `0` `sorry`).
- [ ] `100%` explicit public theorem coverage in `AxiomAudit.lean` verified by set equality (`0` missing, `0` duplicates, `0` stale).
- [ ] Approved axioms only (`{propext, Classical.choice, Quot.sound}`) across every `thmInfo` in the compiled Lean environment.
- [ ] Both Python test suites passing (`test_solve_and_emit.py` and `test_allergen_verify.py`, `0` skips).
- [ ] All new `WR-01`–`WR-13` & `WR-G01`–`WR-G03` regression tests passing.
- [ ] All `8/8` canonical witness files regenerate deterministically (`7/7` Phases 1–8.1 byte-identical to `v0.8.1`/`d420601`; Phase 9 reconciled cleanly).
- [ ] Explicit reconciliation of every before-and-after theorem, test, and SHA-256 delta (no stale hardcoded counts).
- [ ] Custom CSV + CLI multi-output atomicity + template injection + doc-comment checks all verified under temporary directories.
- [ ] All `9` attack files match manifest exit codes & expected diagnostic lines verbatim (zero edits to attack files).
- [ ] Zero unresolved release-blocking findings (`WR-01`–`WR-13` & `WR-G01`–`WR-G03`).
- [ ] Regulatory wording & TCB disclaimers consistent across `SPEC.md`, Lean docstrings, Python templates, and witnesses.
- [ ] Clean Git working tree on local `main` (unpushed until Bryan authorizes Step 6).
