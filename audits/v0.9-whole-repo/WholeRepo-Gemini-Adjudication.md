# `v0.9.0` Whole-Package Adversarial Audit — Independent Gemini Adjudication

- **Repository:** `C:\Users\bryan\dev\robust-formulation-lean` (branch `main`, local only, unpushed)
- **Production Baseline:** `d4206014054163271e06cbf47fd2b36278d5dd17` (`d420601`)
- **ChatGPT Whole-Package Audit Commit:** `442d8b3822540c0f629ed8cb5e5cee1be0b111e1` (`442d8b3`)
- **Audit Scope:** Whole repository prior to `v0.9.0` release (`SPEC.md`, `README.md`, `REPRODUCIBILITY.md`, `RobustFormulation/*.lean`, `python/*.py`, `.github/workflows/ci.yml`, historical `audits/`)
- **Release Recommendation:** **HOLD** pending remediation of accepted blockers (`WR-01`, `WR-02`, `WR-05` + `WR-G01`, `WR-07` + `WR-G02`), pre-`v0.9.0` fixes (`WR-03` + `WR-G03`, `WR-04`, `WR-06`, `WR-08`, `WR-10`, `WR-11`, `WR-12`, `WR-13`), Bryan's sign-off on two policy decisions (`WR-09`, `WR-07`/`WR-G02` custom wrapper mode), and full closure audit.

---

## 1. Executive Summary & Audit Commit Verification

- **Audit commit hygiene verified:** `git show --stat 442d8b3` contains strictly the two audit deliverables: [WholeRepo-Handoff.md](file:///C:/Users/bryan/dev/robust-formulation-lean/audits/v0.9-whole-repo/WholeRepo-Handoff.md) (`271` lines) and [WholeRepoAttack.lean](file:///C:/Users/bryan/dev/robust-formulation-lean/audits/v0.9-whole-repo/WholeRepoAttack.lean) (`76` lines). Working tree clean; zero production files edited.
- **Core kernel verdict:** Zero false Lean 4 theorem implications and **zero nonstandard axioms across the entire compiled environment** (`2,149` `thmInfo` constants checked directly via Lean metaprogramming `collectAxioms`: all `2,149` use subsets of `{propext, Classical.choice, Quot.sound}`). All live blockers sit in:
  1. Missing transitive closure in Phase 9 combined line-order + rework-parent causality (`WR-01`),
  2. Untyped/mixed-arithmetic/ragged-matrix checks in the Phase 1–4 Python LP certificate mirror (`WR-02`),
  3. Non-single-pass template substitution & canonical provenance hardcoding in Phase 5–6 (and Phase 1–4) emitters (`WR-05` + `WR-G01`),
  4. Tier 3 frozen evaluator rebinding to custom caller catalogs in emitted Phase 9 (and Phases 6–8.1) modules (`WR-07` + `WR-G02`),
  plus nine medium-severity Python API, planner, label-consistency, CI audit/replay, and docstring gaps (`WR-03`–`WR-04`, `WR-06`, `WR-08`–`WR-13`, `WR-G03`).
- **Frozen-phase governance result:** **Zero frozen Phase 1–8.1 production Lean modules need reopening.** All Phase 1–8.1 fixes (`WR-02`, `WR-03`/`WR-G03`, `WR-04`, `WR-05`/`WR-G01`, `WR-G02`, `WR-13`) reside cleanly in Python (`python/solve_and_emit.py`, `python/test_solve_and_emit.py`) and `RobustFormulation/AxiomAudit.lean` (`WR-10`), preserving all `7/7` canonical Phase 1–8.1 witness modules **100% byte-identically**.

---

## 2. Independent Baseline Verification (`442d8b3`)

All baseline checks were independently executed on `442d8b3` using PowerShell + Anaconda Python `3.9.7` (`SciPy 1.7.1`) + Lean `v4.36.0`:

| Verification Check | Observed Result | Matches Audit Report? |
|---|---|---|
| `lake build` | `68` jobs, `0` warnings, `0` `sorry`, exit `0` | Yes |
| `lake env lean RobustFormulation/AxiomAudit.lean` | `1,246` declarations, standard axioms `{propext, Classical.choice, Quot.sound}` only, `0` `sorryAx` / `ofReduceBool` / `trustCompiler` | Yes |
| Lean 4 env ground-truth (`collectAxioms` + `findDeclarationRanges?`) | `2,149` total `thmInfo` constants: `1,330` explicit public theorems (`1,246` audited + `84` unaudited), `49` `Prop` structure projections, `770` compiler-generated `.eq_*`/`.inj`/`.sizeOf_spec` lemmas; `0` private theorems; **`0` nonstandard axioms across all `2,149`** | Yes (`1,330`/`1,246`/`84` independently confirmed) |
| `lake env lean audits/v0.9-whole-repo/WholeRepoAttack.lean` | Exit `0`, clean compilation | Yes |
| `python -m unittest python/test_solve_and_emit.py` | `172` passed, `0` skips (`137.695s`; verifies `7/7` witness byte-identity) | Yes |
| `python -m unittest python/test_allergen_verify.py` | `62` passed, `0` skips (`90.033s`; verifies `Phase9Witnesses.lean` byte-identity) | Yes |
| Embedded replay (`WholeRepo-Handoff.md`) | `EMBEDDED_REPLAY_EXIT=0` (every assertion, exploit probe, Lean stdin check, inventory check, and CI probe reproduced verbatim) | Yes |

---

## 3. Master Disposition Table (`WR-01`–`WR-13` & Newly Discovered Extensions)

| ID | Summary | Original Severity | Final Severity | Primary Disposition | Blocking Release? | Bryan Approval? |
|---|---|---|---|---|---|---|
| **WR-01** | Phase 9 transitive line-order + cross-line rework causality cycle | High | **High** | **ACCEPT — RELEASE BLOCKING** | **Yes** | No |
| **WR-02** | Phase 1–4 Python LP mirror float precision, bool/NaN & ragged matrix bypass | High | **High** | **ACCEPT — RELEASE BLOCKING** | **Yes** | No |
| **WR-03** | Phase 6–7 Python iterator consumption falsifying row diagnostics (`[]`) & frozen checks | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-04** | Multi-output CLI partial writes on downstream validation/solve failure | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-05** | Phase 6 `.replace()` repeated template expansion & canonical CSV provenance misattribution | High | **High** | **ACCEPT — RELEASE BLOCKING** | **Yes** | No |
| **WR-06** | Phase 9 CSV identifier (`trial/-lot`) breaks Lean doc comment (`unterminated comment`) | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-07** | Phase 9 generated Tier 3 evaluator binds `skus7` to caller rows (custom catalog `.verified`) | High | **High** | **ACCEPT — RELEASE BLOCKING** | **Yes** | **Yes** (Option A vs B) |
| **WR-08** | Phase 9 `greedy_wash_schedule`/`optimal_single_line_schedule` misses required PAL for `supplierCC` | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-09** | Verified runs allow overlapping `declaredLabel` and `palDeclared` (and unmodeled direct claims) | Medium | **Medium** | **BRYAN DECISION REQUIRED** | Pending ruling | **Yes** |
| **WR-10** | Incomplete `AxiomAudit.lean` explicit coverage (`84` missing public theorems) & count-only CI check | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-11** | CI syntax-blind banned-token grep + shallow glob + omitted/shallow attack replays | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-12** | Phase 9 `B7` template/`Phase9Witnesses` wording (`"safe under 21 CFR § 117.135"`) overclaims facility compliance | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |
| **WR-13** | Mutable Python uppercase defaults (`DEFAULT_TAUS`, `BATCH_5B1`, etc.) allow in-process poisoning | Medium | **Medium** | **ACCEPT — REQUIRED BEFORE v0.9.0** | Before `v0.9.0` | No |

### Newly Discovered Material Extensions (Independently Found by Gemini)

| ID | Extends | Summary | Severity | Disposition & Action |
|---|---|---|---|---|
| **WR-G01** | **WR-05** | Phase 5 (`S:1663–1669`) uses the exact same `.replace()` repeated-expansion bug AND hardcodes `data/sausage_ingredients_p5.csv`; Phases 1–4 (`S:796, 1110`) hardcode `data/sausage_ingredients.csv` on custom CSVs. | **High** | Fix alongside **WR-05** before `v0.9.0` (single-pass `re.sub` + honest custom provenance across Phases 1–6 while keeping canonical outputs identical). |
| **WR-G02** | **WR-07** | Phases 6, 7, 8, and 8.1 (`S:2522, 3553, 4863, 5044, 5841`) also bind `checkFrozen*`/`evaluateFrozen*` inside generated modules to local `streams5`/`bars7`/`stocks7` rows rather than canonical tuples or `checkCustom*`. | **Medium** | Fix cleanly alongside **WR-07** using Bryan's chosen Option A/B across emitted custom modules. |
| **WR-G03** | **WR-03** | Phase 5 Python batch helpers (`plant_batch_failures` `S:1564–1582`, `check_plant_batch` `S:1585–1597`) also consume iterator inputs inside `plant_inputs_valid`, raising `TypeError` on `check_plant_batch(..., iter(m))` and falsely returning `[]` on `plant_batch_failures(..., iter(m))`. | **Medium** | Fix alongside **WR-03** by materializing iterators once in Phases 5, 6, and 7. |

---

## 4. Detailed 15-Point Adjudications (`WR-01` through `WR-13`)

### WR-01 — Phase 9 Transitive Combined Rework & Line-Order Causality
1. **Original finding & severity:** High (`model soundness`) — cross-line rework + line-position ordering creates an impossible causal loop (`0 < 2 < 1 < 0`) accepted as `.verified`.
2. **Independent reproduction result:** **Confirmed verbatim.** Lean `WholeRepoAttack.lean:8–14` proves both `checkSameLineReworkCausal back = true ∧ evaluateFrozenAllergenSchedule back = .verified` AND `(t 0 < t 2) → (t 2 < t 1) → (t 1 < t 0) → False`. Python replay confirms `v.evaluate_frozen_allergen_schedule(back) == 'verified'`.
3. **Exact source file & line references:** `RobustFormulation/AllergenGraph.lean:790–825` (`SameLineReworkCausal`, `checkScheduleInputsValid`), `1635–1663` (`checkDesignatedInputs`, `evaluateDesignatedPlantSchedule`); `RobustFormulation/Phase9Witnesses.lean:100–103` (`evaluateFrozenAllergenSchedule`); `python/allergen_verify.py:548–555, 667–672`.
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `SPEC.md §13.1` (rework DAG causality) & `Phase9-Gemini-Adjudication.md` (`P9-01`, `lines 81–96` excluding wall-clock timestamps across unrelated lines while requiring sequential causality).
5. **Gemini final severity:** **High** (confirmed; valid physical contradiction requiring NO timestamps—only discrete happens-before ordering).
6. **Gemini disposition:** **ACCEPT — RELEASE BLOCKING**.
7. **Technical justification:** ChatGPT is right. While independent parallel runs across unrelated lines need no wall-clock ordering, **two precedence edges induce a strict happens-before relation**: (a) same-line production order (`u.line = v.line ∧ u.position < v.position` implies `u` happens before `v`), and (b) rework ancestry (`p.runId ∈ r.reworkParents` implies `p` happens before `r`). In `back`, Run 0 (`Line_A, pos 0`) takes rework from Run 1 (`Line_B, pos 0`), which takes rework from Run 2 (`Line_A, pos 1`), which follows Run 0 (`pos 0 < 1`). No single-execution timestamp assignment `t : RunId → Nat` can satisfy all direct same-line and rework edges! Direct-edge `SameLineReworkCausal` (`p.line = r.line → p.position < r.position`) missed indirect 2+ hop cross-line loops. **Sufficiency note:** Acyclicity of `LineOrder ∪ ReworkEdge` IS necessary and sufficient for existence of a valid total physical execution order `t : RunId → Nat`, WITHOUT requiring real wall-clock timestamps. Existing `B1–B7` and cross-line rework without return loops remain valid.
8. **Canonical witness impact:** None of `B1–B7` or `Phase9Witnesses` has a combined cycle (`Phase9Witnesses` SHA-256 unchanged from this fix alone).
9. **Lean theorem status:** Existing `evaluateSchedule_verified_sound` / `checkReworkGraphValid_sound` remain logically true of their stated hypotheses, but `ScheduleInputsValid` (`checkScheduleInputsValid`) was **insufficiently scoped** (allowed causal cycles across lines).
10. **Affected layers:** Production Lean (`AllergenGraph.lean`), Python mirror (`allergen_verify.py`), Tiers 1–3, regressions.
11. **Minimum sufficient remediation:** Add decidable combined Kahn topological-order checker `checkCombinedAcyclic (runs : List ProductionRun) : Bool` over `(same-line adjacent/lower-position edges) ∪ (rework parent → child edges)` with kernel theorem proving `∃ t : Nat → Nat` strictly increasing along both relations (`checkCombinedAcyclic_sound`) + corollary `combinedAcyclic_no_cycle`; wire into `checkScheduleInputsValid` and Python mirror `check_combined_acyclic`.
12. **Required regression tests:** Reject `back` (`WR-01` loop) as `.invalid` at Tiers 1–3; accept feasible cross-line interleaving (`A0 → B0`, `B0_parent ← A0`, `A1_parent ← B1`? i.e., acyclic `A0 → B0 → B1 → A1`) as `.verified`.
13. **Acceptance criteria:** `checkCombinedAcyclic` wired cleanly into `checkScheduleInputsValid`; constructive `∃ t` witness theorem audited with standard axioms only; `back` returns `.invalid` in Lean and Python; all existing valid cross-line tests pass.
14. **Dependencies:** Blocks `v0.9.0`; `Phase9Attack` unchanged; `WholeRepoAttack.lean:13` flips to fail after remediation (recorded in release gate).
15. **Bryan approval required?** No (mathematical bug violating agreed causality intent).

---

### WR-02 — Conflicting Python LP Certificates (Mixed Float Arithmetic & Ragged Matrices)
1. **Original finding & severity:** High (`Lean/Python parity`) — `check_farkas_ineq` and `check_primal_dual` accept float rounding contradictions (`1 + 1e-20` on `[[1.], [-1.]]`), accept ragged/empty `A` against non-empty `b` (`LP([], [1], [0])`), and accept `bool`, `float`, `Decimal('NaN')`, or broken `object.__new__(LP)`.
2. **Independent reproduction result:** **Confirmed verbatim.** Python replay returns `True` for `check_farkas_ineq(LP([[1.], [-1.]], [1, -1], [0]), [Q(1)+Q(1,10**20), 1])`, `True` for `check_primal_dual(LP([], [1], [0]), Certificate([0], [0], 0))`, and raises `InvalidOperation` (`Decimal('NaN')`) / `AttributeError` (`object.__new__(LP)`) while accepting `True`/`1.0` instead of rejecting. Lean (`WholeRepoAttack.lean:17–23`) proves exact `checkPrimalDual = true`, exact ray `checkFarkasIneq = false`, and exact empty `checkPrimalDual = false`.
3. **Exact source file & line references:** `python/solve_and_emit.py:334–340` (`LP`), `368–377` (`dot`, `mat_vec`, `vec_mat`), `420–435` (`Certificate`, `check_primal_dual`), `594–599` (`check_farkas_ineq`).
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `SPEC.md §1–3` (exact `Rat` certificate checker; untrusted solver never bypasses exact arithmetic); `Phase7/8/8.1` hardening parity rules in `DECISIONS.md`.
5. **Gemini final severity:** **High** (confirmed; silent unsoundness of the Python LP verifier API on caller-supplied LPs/certificates).
6. **Gemini disposition:** **ACCEPT — RELEASE BLOCKING**.
7. **Technical justification:** Unlike `build_robust_lp` (which constructs exact `Fraction` matrices from validated ingredients), public helpers `LP`, `Certificate`, `dot`, `mat_vec`, `vec_mat`, `check_primal_dual`, and `check_farkas_ineq` live unguarded from Phase 1. Using `zip(mat_vec(lp.A, x), lp.b)` silently drops constraints whenever `len(A) < len(b)` or row lengths `< len(c)`! Coercing elements inside `dot` via `Fraction(a)` turns Python `float` binary representations (where `1.0 + (-1.0) == 0` when `[1.0]` and `-1.0` interact, or `Fraction(float)` only happens inside `dot`, whereas `vec_mat` does raw `y[i] * A[i][j]` causing `1.0 * (1 + 1e-20) -> 1.0` IEEE-754 absorption before exact cancellation!). Canonical CSV pipelines do NOT construct float LP matrices, so zero checked-in Lean certificates are compromised, **but** any external caller importing `solve_and_emit.check_primal_dual` / `check_farkas_ineq` gets unsound results. Fixing this is 100% in Python—no frozen Lean file changes.
8. **Canonical witness impact:** None (canonical pipelines pass exact uniform `Fraction` matrices).
9. **Lean theorem status:** Lean's `checkPrimalDual` / `checkFarkasIneq` already enforce uniform `Fin m → Fin n → Rat` typing (`WholeRepoAttack.lean:21, 23`); Lean soundness is completely intact.
10. **Affected layers:** Shared Phase 1–8.1 public Python API (`solve_and_emit.py`), regression tests (`test_solve_and_emit.py`).
11. **Minimum sufficient remediation:** Harden `LP.__post_init__`, `Certificate.__post_init__`, `check_primal_dual`, `check_farkas_ineq` (plus `dot`/`mat_vec`/`vec_mat` boundaries) to require exact `m × n` rectangular matrices (`len(A) == len(b)` and `∀ row ∈ A, len(row) == len(c)`), coerce elements with a strict exact-rational helper rejecting `bool`, `float`, `NaN`/`Inf`, and broken `object.__new__` records (`ValueError` consistently or `False` on dimension mismatch—note exact contract in Handoff Group A so `check_primal_dual`/`check_farkas_ineq` never crash unexpectedly and never return `True` on `float`/`bool`/`NaN`/ragged `A`).
12. **Required regression tests:** Exact `WholeRepo-Handoff` cases: float ray `[[1.],[-1.]]` raises `ValueError`; ragged `LP([],[1],[0])` and row-length mismatch return `False`/raise per matrix shape check; `bool`, `float`, `Decimal('NaN')`, `Decimal('Inf')`, and `object.__new__(LP)` raise `ValueError`.
13. **Acceptance criteria:** Every matrix entry coerced once via `_exact_rat`; exact `len(A) == len(b)` and rectangular `all(len(r) == len(c) for r in A)` enforced; all canonical `172` Phase 1–8.1 solver tests remain green with `0` witness byte changes.
14. **Dependencies:** Blocks `v0.9.0`. Keep compatible with all internal callers in `solve_and_emit.py` and `test_solve_and_emit.py` (confirm existing tests never pass bare `float`s into `LP`/`Certificate`/`dot`).
15. **Bryan approval required?** No.

---

### WR-03 — Phase 6–7 Iterator Consumption & Misleading Batch Diagnostics *(Extended by WR-G03 to Phase 5)*
1. **Original finding & severity:** Medium (`Lean/Python parity`) — passing a single-use iterator to `dairy_batch_failures` / `cpg_batch_failures` consumes it inside `*_inputs_valid`, making zip produce `[]` (false all-clear!); conversely `check_frozen_dairy_silo_sheet` / `check_frozen_cpg_batch_sheet` reject valid passing stream/ingredient iterators.
2. **Independent reproduction result:** **Confirmed verbatim**, AND independently extended to Phase 5 (`WR-G03`):
   - Replay outputs `[6] [] True False` (dairy) and `[4, 5, 6, 7, 9, 10, 11, 13, 14] [] True False` (CPG).
   - `probe(lambda: se.check_plant_batch(L, I, iter(m)))` crashes with `TypeError` (`ZeroDivisionError`/`False` on consumed iterator!). Additionally `plant_batch_failures(L, I, iter(risky))` falsely returns `[]`!
3. **Exact source file & line references:** `python/solve_and_emit.py:1564–1597` (Phase 5 `plant_batch_failures`, `check_plant_batch`), `2195–2257` (Phase 6 `dairy_batch_inputs_valid`, `dairy_batch_failures`, `check_dairy_batch`, `check_frozen_dairy_silo_sheet`), `3195–3254` (Phase 7 CPG equivalents). *(Note: Phases 8 and 8.1 were already fixed via `_bio_seq` / `_op_seq`.)*
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 8/8.1/9 materialize-once parity rule.
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** Clear Python API parity defect across Phases 5–7. Calling `*_inputs_valid` drains single-pass generators so the caller computes on empty iterables (`[]`), reporting zero row failures on bad batches.
8. **Canonical witness impact:** None (`7/7` witness modules byte-identical).
9. **Lean theorem status:** Lean lists cannot be mutated/exhausted (`WholeRepoAttack.lean:27–30`); purely a Python bug.
10. **Affected layers:** Python APIs (`solve_and_emit.py` Phases 5, 6, 7) and unit tests.
11. **Minimum sufficient remediation:** Materialize iterable arguments once via a shared `_seq(x, label)` helper (rejecting `str`, `bytes`, dicts, non-iterables) at the entry of every Phase 5, 6, and 7 batch validator, row-failure function, designated wrapper, and frozen wrapper (`ings`/`ss`, `masses`, `taus`).
12. **Required regression tests:** Assert list, tuple, and fresh generator produce identical row failures and Boolean decisions across Phases 5, 6, and 7 (including `taus` iterators, valid/invalid sheets, and `str`/`None` rejections).
13. **Acceptance criteria:** List, tuple, and generator equivalence holds on every Phase 5–7 entry point; zero `TypeError`/`ZeroDivisionError`/false-`[]` regressions.
14. **Dependencies:** Cleanly fixes `WR-03` + `WR-G03` together before `v0.9.0`.
15. **Bryan approval required?** No.

---

### WR-04 — Multi-Output CLI Partial Writes on Downstream Failure
1. **Original finding & severity:** Medium (`CLI/emitter integrity`) — `solve_and_emit.py` with valid base CSV + invalid dairy CSV + `--emit ... --emit-phase6 ...` overwrites `--emit` before failing on `--csv-dairy` (`exit 1` leaves base/dairy mismatched across generations), and `--validate-csv` only validates `args.csv`.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay confirms `phase6('--validate-csv') == 0` when `--csv-dairy` contains `NaN`, and running both `--emit x --emit-phase6 y` overwrites `x` (`x.read_bytes() != b'old'`) while failing (`exit 1`) on `y`.
3. **Exact source file & line references:** `python/solve_and_emit.py:5917–5980` (`main()` CLI flag parsing, validation, and sequential `run_pipeline*` writes).
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 7/8.1/9 fail-closed emitter policy (never open/write outputs if verification fails).
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** Multi-flag CLI invocations must be atomic at publication time: `--validate-csv` should validate every CSV needed by the selected flags (or explicitly validate all phase CSVs whose `--csv-*` or `--emit*` flags were supplied), duplicate destination paths must be rejected with `ValueError`/clean error exit, and all requested output texts must be rendered and verified in memory (plus path checks) **before any output file is opened or overwritten**.
8. **Canonical witness impact:** None (canonical `--emit*` bytes unchanged).
9. **Lean theorem status:** N/A (CLI orchestration only).
10. **Affected layers:** `python/solve_and_emit.py` (`main` & pipeline separation into `render_*` vs file write) + `test_solve_and_emit.py`.
11. **Minimum sufficient remediation:** Refactor `solve_and_emit.py` pipelines (`run_pipeline`..`run_pipeline_phase8_1`) to stage `{path: (text, summary)}` in memory for all requested targets before writing any file; reject duplicate destination `Path.resolve()` targets; validate all active CSV inputs on `--validate-csv`.
12. **Required regression tests:** Multi-output failure tests failing at **every** output position (`--emit`, `--emit-phase4`..`--emit-phase8-1`) confirming ALL pre-existing output files keep exact original bytes, plus duplicate-path rejection and `--validate-csv --csv-dairy bad.csv` non-zero exit.
13. **Acceptance criteria:** Zero partial writes on any downstream error; `--validate-csv` validates active CSVs; canonical CLI outputs byte-identical.
14. **Dependencies:** Cleanly pairs with `WR-05` / `WR-G01` template refactors.
15. **Bryan approval required?** No.

---

### WR-05 — Phase 6 Repeated Template Substitution & Provenance Hardcoding *(Extended by WR-G01 to Phases 1–5)*
1. **Original finding & severity:** High (`CLI/emitter integrity`) — custom Phase 6 dairy stream name `sample_@@silo_float@@` is re-substituted by iterative `.replace()` loops into `sample_0.468536` while crediting `data/dairy_streams.csv`, compiling cleanly to a module whose Lean string refers to a false identifier and false canonical source!
2. **Independent reproduction result:** **Confirmed verbatim**, AND independently extended (`WR-G01`):
   - Phase 6 replay prints: `-- GENERATED by python/solve_and_emit.py --emit-phase6 from data/dairy_streams.csv.` and `⟨"sample_0.468536", ...` (Lean exit `0`).
   - Inspection of `solve_and_emit.py` confirms **Phase 5 (`S:1663–1669`)** uses the identical iterative `.replace()` bug (`for k, v in tok.items(): out = out.replace(f"@@{k}@@", str(v))`) AND hardcodes `data/sausage_ingredients_p5.csv` in `LEAN_TEMPLATE_P5`; **Phases 1–4 (`S:796, 1110`)** use `.format(...)` (safe against token injection, but `{`/`}` brace hazard in comments) AND hardcode `data/sausage_ingredients.csv` even when invoked on custom CSVs!
3. **Exact source file & line references:** `python/solve_and_emit.py:774–797` (Phases 1–3), `1090–1112` (Phase 4), `1663–1672` (Phase 5), `2356–2372` (Phase 6), vs. hardened `3358–3372` (Phase 7), `4537–4550` (Phase 8), `5552–5576` (Phase 8.1), `python/allergen_verify.py:1413–1460` (Phase 9).
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 7 (`P7-04`: single-pass `re.sub` + placeholder check) & Phase 8.1 (`P81-04`: exact source-text vs canonical provenance banner).
5. **Gemini final severity:** **High** (confirmed; silent proof-target corruption and false CSV provenance on valid custom inputs).
6. **Gemini disposition:** **ACCEPT — RELEASE BLOCKING**.
7. **Technical justification:** Phases 7, 8, 8.1, and 9 already adopted single-pass `re.sub` (`pattern.sub(...)`) and custom CSV provenance banners, whereas Phases 5 and 6 were left on naive `.replace()` loops (`WR-05`, `WR-G01`). Even though Phases 1–6 reject non-canonical *ingredient/stream ordering or role violations*, legitimate custom re-runs with custom bounds/names (such as renaming `raw_milk` to `sample_@@silo_float@@`) pass and emit silently altered Lean names and false `from data/...csv` headers!
8. **Canonical witness impact:** None (`7/7` canonical Phase 1–8.1 witnesses must remain **100% byte-identical**, using the exact canonical CSV provenance string when `raw_csv == canon_csv` and `tuple(ss) == FROZEN_*`).
9. **Lean theorem status:** Lean proves `("sample_@@silo_float@@" : String) ≠ "sample_0.468536"` (`WholeRepoAttack.lean:33`); Lean soundness is intact, emitter binding was corrupted.
10. **Affected layers:** `python/solve_and_emit.py` (Phases 1–6 templates & provenance logic) + `test_solve_and_emit.py`.
11. **Minimum sufficient remediation:** Use one shared single-pass `_fill_template(template, tok)` (`re.sub` with placeholder-set equality check) across Phases 5–8.1 (Phases 1–4 `.format` kept or sanitized safely against literal `{}`/`@@` provenance), and add honest exact source-text + frozen-contract provenance (`@@provenance@@`) across Phases 1–6 matching Phase 8.1's verified pattern (`raw_csv == canon_csv` → canonical path; contract match → contract note; else `CUSTOM CSV`), preserving canonical emitted bytes **100% unchanged**.
12. **Required regression tests:** Literal `sample_@@...@@` / `{foo}` name tests across Phases 1–9 emitters proving the Lean constant retains the exact original CSV string AND custom CSVs produce an explicit `CUSTOM CSV` provenance header while canonical CSV regeneration remains byte-identical.
13. **Acceptance criteria:** Single-pass template expansion in all emitters; parsed input names equal Lean string literals; custom CSV provenance is never reported as canonical `data/*.csv`; canonical witness SHA-256s unchanged (`7/7`).
14. **Dependencies:** Blocks `v0.9.0`; pairs cleanly with `WR-04` and `WR-07`/`WR-G02`.
15. **Bryan approval required?** No.

---

### WR-06 — Phase 9 CSV Identifiers Breaking Generated Lean Comments
1. **Original finding & severity:** Medium (`CLI/emitter integrity`) — `allergen_verify.py` puts raw `s.sku_id` and `s.name` inside `/-- ... -/` doc comments (`trial/-lot`), causing CLI emit `0` while generated Lean fails with `unterminated comment`.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay outputs `allergen_verify 0 ok` followed by `Lean 1 .../ag.lean:377:0: error: unterminated comment`. Also verified Phases 1–8.1 emitters do NOT interpolate raw CSV item strings into `/--` doc comments (though custom provenance `csv_path.name` comments in `-- ...` could hit `--` or `/-` only across lines, worth checking `\r`/`\n`/`/-` in provenance too).
3. **Exact source file & line references:** `python/allergen_verify.py:225–242` (`_text_ok`), `1437–1440` (`render_witnesses` `sku_defs`), `1463–1467` (`emit_phase9`).
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 6 `lean_str` / Phase 7 `P7-07` emitter compilation reliability.
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** `_text_ok` permits `/` and `-`, which are completely valid in food SKU names (`trial/-lot` or `nut-/mix`), and Lean lexer treats `/-` anywhere inside `/-- ... -/` as a nested block comment opener requiring a matching `-/`. Sanitizing *only the doc comment* (or encoding/escaping `/-`, `-/`, `` ` `` inside the doc comment while keeping `lean_sku(s)`'s string data exact!) fixes Lean compilation without rejecting valid SKU names. Keep canonical `Phase9Witnesses.lean` formatting identical for safe canonical names (`oat_coconut_bar`, etc.).
8. **Canonical witness impact:** None (canonical names contain only `[A-Za-z0-9_]`, so comment output on canonical CSV stays identical).
9. **Lean theorem status:** N/A (generated Lean comment lexing error).
10. **Affected layers:** `python/allergen_verify.py` (`render_witnesses`) + `test_allergen_verify.py`.
11. **Minimum sufficient remediation:** Add a helper `_lean_doc_safe(text: str) -> str` for `sku_defs` doc comments (and sanitize `provenance` comment lines against linebreaks) that preserves ordinary ASCII text unchanged while neutralizing `/-`, `-/`, `--`, and backticks (e.g., rewriting `/-` → `/ -`, `-/` → `- /`, replacing backticks cleanly in doc prose, keeping `lean_sku(s)` 100% literal); also test custom Lean output actually compiles under `lake env lean` on `trial/-lot`, `a-/b`, and ``x`y``.
12. **Required regression tests:** Unit test emitting `trial/-lot` and compiling the generated Lean module cleanly (`exit 0`) while asserting `s.name == "trial/-lot"` in the compiled Lean `sku1.name`.
13. **Acceptance criteria:** Generated modules compile for any `_text_ok`-accepted CSV name; canonical `Phase9Witnesses` unchanged on `WR-06` alone.
14. **Dependencies:** Complements `WR-05` / `WR-07`.
15. **Bryan approval required?** No.

---

### WR-07 — Phase 9 Generated Tier 3 Rebinding to Custom Caller Catalog *(Extended by WR-G02 to Phases 6–8.1)*
1. **Original finding & severity:** High (`Lean/Python parity`) — renaming `milk_whey_bar` to `renamed` in custom CSV causes Python `evaluate_frozen_allergen_schedule(b1)` to return `"invalid"`, whereas the **emitted custom Lean module** binds `evaluateFrozenAllergenSchedule` to its own local `skus7` (`sku1.name = "renamed"`), so Lean verifies `evaluateFrozenAllergenSchedule b1Runs = .verified` on modified data while bannering `CUSTOM CSV`.
2. **Independent reproduction result:** **Confirmed verbatim**, AND independently observed across **Phases 6, 7, 8, and 8.1 (`WR-G02`)**:
   - Replay prints `-- GENERATED by python/allergen_verify.py --emit-phase9 from CUSTOM CSV, differs from FROZEN_ALLERGEN_SKUS.` AND `custom frozen 0` (`assert evaluate_frozen_allergen_schedule(b1) == "invalid"` in Python while `evaluateFrozenAllergenSchedule b1Runs = .verified` in generated Lean!).
   - In Phases 6, 7, 8, and 8.1 (`solve_and_emit.py:2522, 3553, 4863, 5044, 5841`), `checkFrozenDairySiloSheet` / `checkFrozenCpgBatchSheet` / `checkFrozenBioDepotSheet` / `checkFrozenOpDepotSheet` similarly check `streams5` / `bars7` / `stocks7` (local custom-emitted definitions) rather than a hardcoded canonical tuple, so custom-emitted `evaluateFrozen*` certifies custom caller bounds while named `*Frozen*`.
   - Crucially, the **checked-in canonical modules** (`Phase9Witnesses.lean`, etc.) ARE canonical and DO reject renamed rows (`WholeRepoAttack.lean:41`). ChatGPT's finding is strictly about **custom-generated modules** emitted from modified CSVs.
3. **Exact source file & line references:** `python/allergen_verify.py:1033–1042, 1187–1208, 1444`; `RobustFormulation/Phase9Witnesses.lean:84–125`; `python/solve_and_emit.py:2522, 3553, 4863, 5044, 5841`.
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 6 (`P6-01`), Phase 7 (`P7-09`), Phase 8.1 (`P81-04` provenance vs frozen contract), Phase 9 (`P9-12`).
5. **Gemini final severity:** **High** (confirmed; exported public identifier `evaluateFrozenAllergenSchedule` inside custom-emitted files falsely returns `.verified` on custom rows while Python returns `"invalid"`).
6. **Gemini disposition:** **ACCEPT — RELEASE BLOCKING** *(with Bryan sign-off on Option A vs. Option B design choice)*.
7. **Technical justification:** A generated Lean module produced from a custom CSV must NEVER claim to be the frozen Tier 3 benchmark on modified rows. Two clean architectures exist (both preserve canonical checked-in modules 100% identically when source == canonical CSV):
   - **Option A (Recommended):** Keep `canonicalSkus7` (hardcoded canonical `FROZEN_ALLERGEN_SKUS` independently of `sku0..sku6`) inside generated Phase 9 modules, bind `checkFrozenAllergenSchedule`/`evaluateFrozenAllergenSchedule` strictly to `canonicalSkus7` (so Lean's Tier 3 matches Python `"invalid"` whenever any used SKU was altered, and `.verified` on untouched runs just like Python's `FROZEN_ALLERGEN_SKUS` check!), AND generate `checkCustomAllergenSchedule` / `evaluateCustomAllergenSchedule` bound to caller `skus7`. Apply matching `canonical*` vs `evaluateCustom*` separation across custom-emitted Phase 6–8.1 templates (note: Phase 6–8.1 already document `streams5`/`bars7`/`stocks7` as custom unless canonical banner, so emitting explicit `canonicalStreams5`/`canonicalBars7`/`canonicalStocks7` on custom emissions or omitting `Frozen` defs when custom eliminates every ambiguity).
   - **Option B:** Emit `Frozen*` definitions **only** on canonical CSVs, and emit `evaluateCustom*` ONLY (omitting `evaluateFrozen*` completely) when emitting from a custom CSV.
8. **Canonical witness impact:** Zero change to canonical checked-in `Phase6..9Witnesses.lean` when emitted from `data/*.csv` (`FROZEN_*` canonical match keeps exact byte identity—verified carefully in Wave B!).
9. **Lean theorem status:** Checked-in `Phase9Witnesses.evaluateFrozenAllergenSchedule` is sound (`WholeRepoAttack.lean:41`); custom-generated `Phase9Witnesses` bound the name `skus7` loosely to custom rows.
10. **Affected layers:** `python/allergen_verify.py` (`LEAN_TEMPLATE_P9` / `render_witnesses`), `python/solve_and_emit.py` (custom emitter mode Phases 6–8.1, `WR-G02`), Python & Lean custom-emit tests.
11. **Minimum sufficient remediation:** Implement Bryan's approved Option A (or Option B) across Phase 9 and Phases 6–8.1 custom emissions, keeping canonical CSV emission 100% byte-identical.
12. **Required regression tests:** Custom CSV renaming a used row (`SKU1`) and an unused row (`SKU6` in `b1`) — verify Lean and Python verdicts agree for both (`b1` stays `.verified` only if every used SKU equals canonical `FROZEN_ALLERGEN_SKUS`, `b3opt` turns `.invalid` when `SKU6` changes, custom helper passes). Same test for Phase 6–8.1 custom emits (`WR-G02`).
13. **Acceptance criteria:** Lean/Python agreement across custom and canonical Tier 3 evaluators; zero custom data passing a frozen Tier 3 symbol; `8/8` canonical witnesses byte-identical.
14. **Dependencies:** Blocks `v0.9.0`; requires Bryan decision (Option A vs B) and pairs with `WR-05` / `WR-06`.
15. **Bryan approval required?** **Yes** (choose Option A vs. Option B for custom-CSV frozen symbol behavior).

---

### WR-08 — Phase 9 Planner Failing to Construct Required `palDeclared` for `supplierCC`
1. **Original finding & severity:** Medium (`Lean/Python parity`) — `optimal_single_line_schedule([z])` returns `None` on a single oat SKU with `supplier_cc=('sesame',)` because `greedy_wash_schedule` sets `pal=()`, even though the run with `pal=('sesame',)` is `.verified` with `0` washes.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay prints `None verified`, and Lean (`WholeRepoAttack.lean:44–48`) confirms `evaluateSchedule [one] = .indeterminate`, `evaluateDesignatedPlantSchedule [{one with palDeclared := [.sesame]}] = .verified`, `changeoverWashCount = 0`.
3. **Exact source file & line references:** `python/allergen_verify.py:596–632` (`unresolved_possible_exposure`, `check_run_compliant`), `887–921` (`greedy_wash_schedule`, `optimal_single_line_schedule`).
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 9 (`P9-06` + `P9-GATE3-R01` `unresolvedPossibleExposure`).
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** `greedy_wash_schedule` predated `P9-06` and `P9-GATE3-R01`. When iterating through `order`, it only tracked confirmed `residue` and passed `pal=()` to `make_run`. Even better: notice `optimal_single_line_schedule` ALSO doesn't search rework plans (`parents=()`) and shouldn't conflate search failure (`None`) with mathematical infeasibility (only Lean `evaluateScheduleWithAntichain` proves infeasibility). Updating `greedy_wash_schedule` to compute `poss` alongside `residue`, skip unneeded washes against `poss` OR wash when `free_from` collides with `poss` (washing `poss ∩ free_from` cleanly alongside non-matching `residue`!), and assign `pal = tuple(dict.fromkeys(a for a in (s.supplier_cc + poss_after_wash) if a not in s.direct))` makes the greedy planner complete over `supplier_cc` on zero-rework single-line schedules!
8. **Canonical witness impact:** None (`FROZEN_ALLERGEN_SKUS` has `supplier_cc = ()`, so `B1–B3` solver schedules stay identical).
9. **Lean theorem status:** Lean (`WholeRepoAttack.lean:47–48`) confirms `0`-wash schedule exists.
10. **Affected layers:** `python/allergen_verify.py` (`greedy_wash_schedule`, `optimal_single_line_schedule` docstring) + `test_allergen_verify.py`.
11. **Minimum sufficient remediation:** Track `possible_cc` state in `greedy_wash_schedule` (clearing both `residue` and `possible_cc` intersecting `free_from` or not matching direct, when safe wash is performed), set `pal = unresolved_possible_exposure`, and document that `optimal_single_line_schedule` returning `None` means no heuristic wash plan was found (not mathematical infeasibility).
12. **Required regression tests:** `WR-08` oat-sesame-CC SKU returns a valid `0`-wash schedule with `pal=('sesame',)` verified by `evaluate_designated_plant_schedule`; downstream `free_from=('sesame',)` triggers wash or `None` safely; impossible `direct=('milk',)` + `free_from=('milk',)` still returns `None` and documents non-infeasibility.
13. **Acceptance criteria:** `greedy_wash_schedule` produces compliant `pal` on `WR-08` and preserves `B1–B3` optimal schedules; generator/tuple inputs supported.
14. **Dependencies:** Builds cleanly on `P9-GATE3-R01` `unresolved_possible_exposure`.
15. **Bryan approval required?** No.

---

### WR-09 — Verified Schedules Permitting Overlapping `declaredLabel` and `palDeclared` (and Unmodeled Direct Claims)
1. **Original finding & severity:** Medium (`label policy gap`) — `SKU0` (`direct=[]`) on `Line_B` declaring both `declaredLabel = [.milk]` and `palDeclared = [.milk]` satisfies `checkLabelConsistent` and `evaluateFrozenAllergenSchedule = .verified`.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay prints `verified`; Lean (`WholeRepoAttack.lean:51–54`) proves `checkLabelConsistent [extra] extra = true ∧ evaluateFrozenAllergenSchedule [extra] = .verified ∧ checkDisjoint extra.declaredLabel extra.palDeclared = false`. Also checked ALL existing passing `B1–B7` and `Phase9Regressions` benchmarks: **none** declare extra direct allergens (`declaredLabel` always equals `effectiveDirect` set-wise on every passing control).
3. **Exact source file & line references:** `RobustFormulation/AllergenGraph.lean:572–590` (`LabelConsistent`, `checkLabelConsistent`), `647–658` (`RunCompliant`, `checkRunCompliant`); `python/allergen_verify.py:609–632`; `RobustFormulation/Phase9Witnesses.lean:100–103`.
4. **Relevant `SPEC.md` / `DECISIONS.md`:** FDA Final Guidance Edition 5 (Jan 2025, D.14): contradictory/simultaneous `"Contains milk"` and `"May contain milk"` is misleading under `21 U.S.C. § 343(a)`; `P9-04` and `P9-GATE3-R01` in `DECISIONS.md`.
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **BRYAN DECISION REQUIRED** *(Gemini recommends accepting `DisjointSet r.declaredLabel r.palDeclared` AND exact direct-label equality `SetEq r.declaredLabel (effectiveDirect runs r)` or preserving optional extra direct declarations per Bryan's call—see Section 7 Policy Decision 1)*.
7. **Technical justification:** Why did this slip through `P9-04` and `P9-GATE3-R01`? `LabelConsistent` checked `DisjointSet r.palDeclared (effectiveDirect runs r)` instead of `DisjointSet r.palDeclared r.declaredLabel` (or `r.declaredLabel ++ effectiveDirect runs r`). Under FDA Edition 5 D.14, stating BOTH `"Contains Milk"` (`declaredLabel`) and `"May Contain Milk"` (`palDeclared`) on the same label is contradictory regardless of whether milk came from the recipe or an extra voluntary declaration! Meanwhile, whether `declaredLabel` should be allowed to carry **extra unmodeled direct allergens** beyond `effectiveDirect` (`SubSet effectiveDirect declaredLabel`, e.g., precautionary over-declaration treated as `Contains`) vs. exact equality (`SetEq declaredLabel effectiveDirect`) is a genuine product/QA policy call (note: keeping `checkCrossContactSafe` independent of `declaredLabel` and `palDeclared` ensures adding `DisjointSet r.declaredLabel r.palDeclared` does NOT break `label_does_not_excuse_cross_contact` or `pal_does_not_excuse_cross_contact`!). Also verify `runCompliant_pal_witness` still holds effortlessly since `palWitness` sets `declaredLabel := effectiveDirect runs r` and `palDeclared := unresolvedPossibleExposure runs st r` (disjoint by construction!).
8. **Canonical witness impact:** Zero impact on `B1–B7` or existing `Phase9Gate3` passing tests (confirmed programmatically: every passing benchmark has `set(r.label) == set(effective_direct(runs, r))` and `pal` disjoint from `label`). *(Note: check `Phase9Witnesses` / `Phase9Regressions` `b4Runs` Run 1 sets `label = skuDirect sku5` when `effectiveDirect = sku5`, which already equals! Verify if `Phase9Regressions` `line 270` or `label_does_not_excuse_cross_contact` passes extra labels — wait: `label_does_not_excuse_cross_contact` operates on `checkCrossContactSafe`, NOT `checkRunCompliant`, so it is unaffected; check `pal_cannot_cover_residue` too — unaffected!)*
9. **Lean theorem status:** `LabelConsistent` (`AllergenGraph.lean:572`) checked only `effectiveDirect`, omitting `r.declaredLabel`.
10. **Affected layers:** `AllergenGraph.lean`, `Phase9Regressions.lean`, `allergen_verify.py`, `test_allergen_verify.py`, `Phase9Witnesses.lean` (re-verify invariants).
11. **Minimum sufficient remediation:** Add `DisjointSet r.declaredLabel r.palDeclared` to `LabelConsistent` / `checkLabelConsistent` and Python `check_label_consistent` (and add `SubSet r.declaredLabel (effectiveDirect runs r)` if Bryan chooses exact declaration matching, OR explicitly document conservative `"Contains"` over-declaration without contradictory PAL). Preserve `runCompliant_pal_witness`, `pal_does_not_excuse_cross_contact`, and `label_does_not_excuse_cross_contact`.
12. **Required regression tests:** `WR-09` (`SKU0` on `Line_B` with `label=[.milk], pal=[.milk]`) returns `.indeterminate` in Lean & Python; existing `P9-04`/`P9-GATE3-R01` controls remain green.
13. **Acceptance criteria:** `checkDisjoint r.declaredLabel r.palDeclared` false → `.indeterminate`; `runCompliant_pal_witness` proved; Python parity matches 100%.
14. **Dependencies:** `WholeRepoAttack.lean:54` flips to fail after remediation (`WR-09` blocked).
15. **Bryan approval required?** **Yes** (Policy Decision 1: disallow label/PAL overlap + decide on extra direct declarations in `declaredLabel`).

---

### WR-10 — Incomplete `AxiomAudit.lean` Coverage & Count-Only CI Check
1. **Original finding & severity:** Medium (`CI/audit gap`) — CI checks only `count == 1246` and a text grep; `84` public theorems across `BoxRobust`, `Certificates`, `Checker`, `CoupledSimplex`, `Phase4Witnesses`, `RobustLP`, and `Witnesses` lack explicit `#print axioms` entries.
2. **Independent reproduction result:** **Confirmed verbatim and deeply refined via Lean metaprogramming!**
   - Using `lake env lean` with `findDeclarationRanges?` and `collectAxioms`:
     - Total `thmInfo` constants under `RobustFormulation.*` in compiled environment = **`2,149`** (`0` nonstandard axioms across ALL `2,149`!).
     - Of those `2,149`: **`770`** are compiler-generated (`.eq_*`, `.inj`, `.injEq`, `.sizeOf_spec`, `.brecOn`, `.ofNat_ctorIdx`), **`49`** are `Prop`-valued structure fields (`RobustEndpoints.*`, `CoupledEndpoints.*`, `SlabCoreEndpoints.*`, `SlabEndpoints.*`), and **`1,330`** are explicit public `theorem`/`lemma` declarations (`1,246` audited in `AxiomAudit.lean` + the exact **`84`** missing theorems listed in `WholeRepo-Handoff.md:96–108`). `0` private theorems; `0` stale `AxiomAudit` entries.
   - **Why `grep`-based count fails:** Under a constant count (`1246`), omitting one theorem and duplicating another passes `count == 1246`; checking only a regex blacklist misses an arbitrary custom `axiom bad : False` with a different name!
3. **Exact source file & line references:** `.github/workflows/ci.yml:48–60`; `RobustFormulation/AxiomAudit.lean`; missing theorems in `BoxRobust.lean`, `Certificates.lean`, `Checker.lean`, `CoupledSimplex.lean`, `Phase4Witnesses.lean`, `RobustLP.lean`, `Witnesses.lean`.
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 3/4/5/7/8/9 zero-`sorry` & standard-axioms-only invariant.
5. **Gemini final severity:** **Medium** (confirmed; CI soundness assurance gap, though zero nonstandard axioms actually exist).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** Adding `84` `#print axioms` lines to `AxiomAudit.lean` closes the backlog cleanly without touching any frozen production module. More importantly, replacing fragile fixed-count bash checks with a **Lean-environment verification script** that inspects `env.constants` directly via `collectAxioms` enforces: (1) zero `ConstantInfo.axiomInfo` declarations under `RobustFormulation.*`, (2) every `thmInfo` in the compiled package (all `2,149+`, not merely manual lists) uses ONLY `{propext, Classical.choice, Quot.sound}`, and (3) exact set equality between all explicit public theorems (excluding structure projections/compiler eqs) and unique `#print axioms` entries in `AxiomAudit.lean` (rejecting omissions, duplicates, and stale names automatically!).
8. **Canonical witness impact:** None (`AxiomAudit.lean` and CI only).
9. **Lean theorem status:** Verified `0` nonstandard axioms across all `2,149` `thmInfo` constants today.
10. **Affected layers:** `RobustFormulation/AxiomAudit.lean`, `.github/workflows/ci.yml`, CI helper script + test.
11. **Minimum sufficient remediation:** Append all `84` missing theorems (plus any new WR-01/WR-09 theorems) to `AxiomAudit.lean`; run a Lean metaprogramming audit check in CI enforcing `{propext, Classical.choice, Quot.sound}` allowlist over ALL compiled `thmInfo` constants and exact set equality against deduplicated `AxiomAudit.lean` targets (testing 1 omission + 1 duplicate at constant count fails cleanly).
12. **Required regression tests:** Unit/CI test proving simulated 1-omission + 1-duplicate in `AxiomAudit` fails, and a simulated nonstandard axiom file fails allowlist verification.
13. **Acceptance criteria:** `MISSING_FROM_AUDIT = 0`, `DUPLICATES = 0`, `NON_STD_AXIOMS = 0` across 100% of compiled Lean `thmInfo` constants.
14. **Dependencies:** Should run last after Group A/D add new Phase 9 theorems.
15. **Bryan approval required?** No.

---

### WR-11 — CI Banned-Construct Scanner & Historical Attack Replay Gaps
1. **Original finding & severity:** Medium (`CI/audit gap`) — CI `grep` only scans top-level `RobustFormulation/*.lean` (would miss subdirectories), skips `--` comments (failing on `def x := "sorry"` string literals or `/- sorry -/` block comments), omits `Phase2`, `Phase4`, and `Phase9` attack files, and checks `Phase6Attack` only by line count (`7`) rather than diagnostic identity.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay confirms `/- sorry -/` and `def exampleName := "sorry"` pass CI filter `True`, `Phase2Attack` (`exit 1`, lines `43,44,46`), `Phase4Attack` (`exit 1`, lines `7,8,13`), `Phase5`/`7`/`8`/`8-1` (`exit 0`), `Phase9Attack` (`exit 1`, `11` errors) omitted from CI!
3. **Exact source file & line references:** `.github/workflows/ci.yml:38–46, 62–75`; `audits/phase-*/*Attack.lean`; `audits/v0.9-whole-repo/WholeRepoAttack.lean`.
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` `6077ffc` CI grep fix; `Phase9-Claude-Remediation.md §3`.
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** Replacing fragile POSIX `grep` with a lightweight recursive Python lexer over `RobustFormulation/**/*.lean` (tracking nested `/- ... -/` block comments, `--` line comments, and escaped `"..."` strings cleanly) eliminates both false positives on documentation strings and false negatives in subdirectories/inline trailing `-- sorry` after real code (`/- sorry -/`). Similarly, replacing ad-hoc bash attack commands with a small manifest-driven attack verifier covering **all 9 attack files** (`Phase2`, `Phase4`, `Phase5`, `Phase6`, `Phase7`, `Phase8`, `Phase8-1`, `Phase9`, `WholeRepoAttack`) checks exact exit codes AND pinned error line numbers / diagnostic messages—ensuring nobody accidentally masks a broken invariant under a different compile error!
8. **Canonical witness impact:** None (CI & test tooling only).
9. **Lean theorem status:** N/A (CI integrity).
10. **Affected layers:** `.github/workflows/ci.yml`, recursive scanner & attack-manifest script/test.
11. **Minimum sufficient remediation:** Add recursive Lean-lexer scanner (scanning `RobustFormulation.lean` + `RobustFormulation/**/*.lean`) rejecting any `sorry`/`admit`/`native_decide`/`ofReduceBool`/`trustCompiler` token outside comments and strings; add manifest-driven attack checker verifying expected exit code & exact error lines across all historical attack files (`Phase2`: `43,44,46`; `Phase4`: `7,8,13`; `Phase6`: `29,36,46,58,81,114,127`; `Phase9`: `18,26,33,43,48,53,58,70,107`; `WholeRepo`: failing lines after `WR-01`/`WR-09`; `Phase5`/`7`/`8`/`8-1`: `exit 0`).
12. **Required regression tests:** Lexer unit test (`-- sorry`, `/- sorry -/`, `"sorry"` allowed vs. real `sorry` / nested-unclosed / subdirectory `sorry` caught) + CI manifest run.
13. **Acceptance criteria:** Zero false negatives on subdirectory or code tokens; zero false positives on comments/strings; all 9 attack files verified deterministically in CI.
14. **Dependencies:** Update expected `WholeRepoAttack.lean` error lines only for remediated `WR-01`/`WR-09` invariants without modifying `WholeRepoAttack.lean`.
15. **Bryan approval required?** No.

---

### WR-12 — Phase 9 `B7` Template & `Phase9Witnesses` Word Overclaim (`"safe under 21 CFR § 117.135"`)
1. **Original finding & severity:** Medium (`documentation/regulatory overclaim`) — `Phase9Witnesses.lean:354` and `python/allergen_verify.py:1389` docstring above `b7Milk` still state `"safe under 21 CFR § 117.135"`, even though `SPEC.md:359` was recently refined to `"satisfies the modeled sanitation and cross-contact constraints"`.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay outputs `python/allergen_verify.py [1389]` and `RobustFormulation/Phase9Witnesses.lean [354]`. Verified primary sources: `21 CFR § 117.135(c)(2)(i)-(ii), (c)(3)(i)-(ii)` governs actual facility allergen controls and written sanitation controls, which Lean cannot verify without physical facility validation.
3. **Exact source file & line references:** `python/allergen_verify.py:1389` (`LEAN_TEMPLATE_P9`); `RobustFormulation/Phase9Witnesses.lean:354` (`b7Milk` docstring). Also checked `README.md` (`v0.8.1` release prep will update it separately) and `REPRODUCIBILITY.md` (clean).
4. **Relevant `SPEC.md` / `DECISIONS.md`:** Bryan's `2026-12-16` P9-07 sign-off (`"satisfies the modeled sanitation and cross-contact constraints"`); `SPEC.md:359`.
5. **Gemini final severity:** **Medium** (confirmed; stray stale phrase left behind during R2 wording pass).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** Exact leftover string from before R2. Replacing `"safe under 21 CFR § 117.135"` with `"passes the modeled schedule checks under the stated wash assumptions"` aligns `Phase9Witnesses.lean` and `LEAN_TEMPLATE_P9` with `SPEC.md:359` and Bryan's P9-07 ruling.
8. **Canonical witness impact:** Intentional docstring-only change to `Phase9Witnesses.lean` (updating its SHA-256 hash cleanly; zero theorem statement or benchmark value change). Phases 1–8.1 unchanged.
9. **Lean theorem status:** Unchanged (`B7_washed_not_dedicated` proves modeled `checkScheduleSafe b7Milk = true`).
10. **Affected layers:** `python/allergen_verify.py:1389`, regenerated `RobustFormulation/Phase9Witnesses.lean`, `python/test_allergen_verify.py`.
11. **Minimum sufficient remediation:** Update `LEAN_TEMPLATE_P9` docstring above `b7Milk`, regenerate `Phase9Witnesses.lean`, and add a Python test asserting the updated phrase and zero matches for `"safe under 21 CFR"`.
12. **Required regression tests:** Unit test checking `Phase9Witnesses.lean` contains `"passes the modeled schedule checks under the stated wash assumptions"` and does not contain `"safe under 21 CFR"`.
13. **Acceptance criteria:** Zero `"safe under 21 CFR"` strings anywhere in `RobustFormulation/` or `python/`; `Phase9Witnesses.lean` regenerates byte-identically.
14. **Dependencies:** Runs before final `v0.9.0` SHA-256 manifest capture.
15. **Bryan approval required?** No (already aligned with Bryan's P9-07 ruling).

---

### WR-13 — Mutable Phase 5 Default Scale Tolerances (`DEFAULT_TAUS`, `BATCH_5B1`, etc.)
1. **Original finding & severity:** Medium (`Lean/Python parity`) — `DEFAULT_TAUS`, `BATCH_5B1`, `BATCH_5B2`, `REQUIRED_HEADERS`, `VALID_ROLES`, `VALID_PROTEIN_GROUPS`, `LEAN_ROLE`, and `CASE_C_PROTEIN_MIN` in `solve_and_emit.py` are mutable `list`/`set`/`dict` module constants; mutating `DEFAULT_TAUS[:]` silently alters subsequent `check_plant_batch` default calls in the same Python process.
2. **Independent reproduction result:** **Confirmed verbatim.** Replay outputs 8 mutable uppercase globals in `solve_and_emit` (`0` in `allergen_verify`), and demonstrates mutating `DEFAULT_TAUS[:] = [Q(0)]*6` flips a shifted failing batch `m` from `False` to `True` on an unchanged default `check_plant_batch(L, I, m)` call.
3. **Exact source file & line references:** `python/solve_and_emit.py:1471, 1603–1604` (and module globals listed by replay), `1564–1597`; `python/test_solve_and_emit.py:506, 599, 603, 617, 624`.
4. **Relevant `SPEC.md` / `DECISIONS.md`:** `DECISIONS.md` Phase 7/8.1 immutable-constant & `__slots__` hardening policy (Phases 7–9 already use `tuple`/`frozenset`/`MappingProxyType`).
5. **Gemini final severity:** **Medium** (confirmed).
6. **Gemini disposition:** **ACCEPT — REQUIRED BEFORE v0.9.0**.
7. **Technical justification:** Purely an in-process Python mutability bug (not a Lean defect—`WholeRepoAttack.lean:61–64` verifies Lean `defaultScale` is immutable). Converting those 8 globals to `tuple` / `frozenset` / `MappingProxyType` closes the inconsistency with Phases 7–9 without affecting any frozen Lean module or witness byte. Check the 5 places in `test_solve_and_emit.py` where `BATCH_5B1 + [0]` assumes `BATCH_5B1` is a `list` (`list(se.BATCH_5B1) + [0]` or `(..., 0)`).
8. **Canonical witness impact:** None (`7/7` witness modules byte-identical).
9. **Lean theorem status:** Unchanged (`OperationalMargins.defaultScale` is immutable in Lean).
10. **Affected layers:** `python/solve_and_emit.py`, `python/test_solve_and_emit.py`.
11. **Minimum sufficient remediation:** Freeze all 8 uppercase globals (`tuple`, `frozenset`, `MappingProxyType`) and ensure internal copies (`tuple(...)`) prevent mutation; update the 5 list concatenations in `test_solve_and_emit.py` cleanly.
12. **Required regression tests:** Assert `DEFAULT_TAUS`, `BATCH_5B1`, `BATCH_5B2`, etc. are immutable (`TypeError` on item assignment or mutation attempt) and confirm shifted `m` fails under default scale and passes only with explicit alternative `taus=[0]*6`.
13. **Acceptance criteria:** Zero mutable `list`/`set`/`dict` uppercase module constants in `solve_and_emit.py` and `allergen_verify.py`; `172/172+` tests pass.
14. **Dependencies:** Clean standalone Group C fix; keep Phase 8/9 frozen style parity.
15. **Bryan approval required?** No.

---

## 5. Special Audits Summary (`Section 6A–6E`)

### 6A. Formal Verification & Axiom Coverage
- Lean 4 environment ground truth (`d420601` / `442d8b3`): **`2,149` `thmInfo` constants** under `RobustFormulation.*`, of which **`1,330`** are explicit source-located public `theorem`/`lemma` declarations (`1,246` audited in `AxiomAudit.lean` + `84` unaudited), `49` are `Prop`-valued structure projections, and `770` are compiler-generated `.eq_*`/`.inj`/`.sizeOf_spec`/`.brecOn`/`.ofNat_ctorIdx` lemmas.
- **`0` nonstandard axioms across all `2,149` `thmInfo` constants** (`{propext, Classical.choice, Quot.sound}` subsets only).
- **CI upgrade (`WR-10`):** Add the `84` missing theorems to `AxiomAudit.lean`, and enforce in CI via a compiled Lean metaprogramming script: (a) `0` `axiom` constants in `RobustFormulation.*`, (b) `{propext, Classical.choice, Quot.sound}` allowlist over ALL compiled `thmInfo` constants, and (c) exact set equality between explicit source theorems and unique `#print axioms` targets in `AxiomAudit.lean`.

### 6B. Frozen-Phase Governance (Phases 1–8.1 Remain Intact)
- **Zero frozen Phase 1–8.1 production Lean files are reopened.**
- **Zero canonical benchmark math or `7/7` witness byte changes** are needed for Phases 1–8.1 (`WR-02`, `WR-03`/`WR-G03`, `WR-04`, `WR-05`/`WR-G01`, `WR-G02`, `WR-13` are strictly Python + `AxiomAudit.lean`, keeping every Phase 1–8.1 witness SHA-256 unchanged).
- Only open production Lean module is Phase 9 (`AllergenGraph.lean`, plus regenerated `Phase9Witnesses.lean`, `Phase9Regressions.lean`, and `AxiomAudit.lean`).

### 6C. Regulatory & Primary-Source Audit (`WR-09`, `WR-12`)
Verified directly against primary federal authorities:
1. **`21 U.S.C. § 343(w)`** — Mandatory declaration of the 9 major food allergens used as direct/formulated ingredients (including rework carry-in).
2. **`21 U.S.C. § 343(a)`** — Prohibits false or misleading labeling; basis of FDA Edition 5 D.14 stating simultaneous `"Contains X"` and `"May contain X"` (or `"X-free"` + `"May contain X"`) is misleading.
3. **`21 CFR § 117.135(c)(2)(i)–(ii)` & `(c)(3)`** — cGMP / Preventive Controls rules requiring actual facility cross-contact protection, finished-label controls, and sanitation controls (`validatedWetWash` assumption cannot establish physical plant adherence).
4. **FDA Final Guidance Edition 5 (Jan 2025, D.11, D.14, D.15)** — Non-binding guidance; PAL is voluntary, not governed by `§ 343(w)`, never substitutes for cGMP preventive controls, and cannot overlap declared ingredients.
5. **Conservative Internal Plant Policies** — Unresolved possible exposure PAL requirement, `Line_B` major-allergen-free rule, `< LOD` free-from block (`strictDedicatedFree`): explicitly marked as internal house policy, **never** represented as statutory FDA mandates.

### 6D. Historical Attack Replay Classification (All 9 Files)
| Attack File | Baseline Status & Exact Errors | Classification & Expected Post-Remediation State |
|---|---|---|
| `audits/phase-2/Phase2Attack.lean` | `exit 1` (lines `43, 44, 46`) | Historical remediated invariant checks -> CI verifies exact 3 expected errors |
| `audits/phase-4/Phase4Attack.lean` | `exit 1` (lines `7, 8, 13`) | Historical remediated invariant checks -> CI verifies exact 3 expected errors |
| `audits/phase-5/Phase5Attack.lean` | `exit 0` | Bounded/doc exploit demonstrations -> CI verifies `exit 0` |
| `audits/phase-6/Phase6Attack.lean` | `exit 1` (lines `29, 36, 46, 58, 81, 114, 127`) | Historical remediated invariant checks -> CI verifies exact 7 errors |
| `audits/phase-7/Phase7Attack.lean` | `exit 0` | Bounded/doc demonstrations -> CI verifies `exit 0` |
| `audits/phase-8/Phase8Attack.lean` | `exit 0` | Bounded/doc demonstrations -> CI verifies `exit 0` |
| `audits/phase-8-1/Phase8_1Attack.lean` | `exit 0` | Bounded/doc demonstrations -> CI verifies `exit 0` |
| `audits/phase-9/Phase9Attack.lean` | `exit 1` (lines `18, 26, 33, 43, 48x2, 53x2, 58, 70, 107`) | Remediated invariants (`Line_B` + `LineState`) -> CI verifies exact expected errors |
| `audits/v0.9-whole-repo/WholeRepoAttack.lean` | `exit 0` (baseline `442d8b3`) | Preserved untouched; expected `exit 1` specifically on remediated `WR-01` (line `13`) and `WR-09` (line `54`) *(plus custom `WR-07` stays model-based or isolated cleanly)* |

### 6E. Release Compatibility Matrix
- **Preserved 100% Unchanged:** All Phases 1–8.1 Lean modules, theorem statements, `58` exact rational benchmarks, Price of Robustness values, four-valued LP verdict semantics, and `7/7` canonical Phase 1–8.1 witness module bytes (`Witnesses.lean`..`Phase8_1Witnesses.lean`).
- **Intentional Compatibility Refinements (Phase 9 & Python Hardening):**
  1. `WR-01`: `checkScheduleInputsValid` tightens to reject indirect cross-line causal cycles (`.invalid`).
  2. `WR-09`: `LabelConsistent` rejects overlapping `declaredLabel` and `palDeclared` (`.indeterminate`).
  3. `WR-12`: `Phase9Witnesses.lean` docstring update shifts its SHA-256 hash cleanly (benchmarks `B1–B7` unchanged).
  4. `WR-13`: `solve_and_emit.py` 8 module constants become immutable (`tuple`/`frozenset`/`MappingProxyType`).

---

## 6. Two Policy Decisions Requiring Bryan's Approval (Before Production Remediation)

1. **Decision 1 — `WR-09` Label Consistency (`declaredLabel` vs. `palDeclared` & Extra Direct Allergens):**
   - **Plain QA Explanation:** Right now, a product with zero milk in its formula (`SKU0` on `Line_B`) can declare BOTH `"Contains: Milk"` AND `"May contain: Milk"` and pass verification—even though FDA Edition 5 D.14 considers declaring `"May contain"` for an already declared allergen contradictory and misleading. Separately, should a planner be allowed to declare *extra* direct allergens in `declaredLabel` that aren't in the ingredient formula or rework ancestry (conservative over-labeling), OR should `declaredLabel` have to match `effectiveDirect` cleanly?
   - **Gemini Recommendation:**
     - **(a) Approve forbidding `declaredLabel ∩ palDeclared ≠ ∅` unconditionally** (eliminates the contradictory `"Contains X + May contain X"` case immediately, zero benchmark impact).
     - **(b) Approve requiring exact formula/rework correspondence `SetEq r.declaredLabel (effectiveDirect runs r)`** (so unsubstantiated ghost `"Contains Milk"` claims on a dairy-free SKU also fail rather than slipping through unverified; verified zero passing benchmarks in `B1–B7` or `Phase9Regressions` are broken).
2. **Decision 2 — `WR-07` & `WR-G02` Custom-CSV Generated `Frozen*` Evaluator Design:**
   - **Plain QA Explanation:** When someone emits a Lean file from a *modified* custom CSV (say renaming `milk_whey_bar`), right now the generated file defines `evaluateFrozenAllergenSchedule` against the caller's custom `skus7` list—so running that custom file's `Frozen` check on modified data says `.verified` even though the banner admits `CUSTOM CSV`.
   - **Gemini Recommendation:** **Option A** — In custom-generated Lean modules, bind `evaluateFrozen*` / `checkFrozen*` strictly to an independent hardcoded `canonicalSkus7` (matching canonical `FROZEN_ALLERGEN_SKUS`, so Lean returns `.invalid` on renamed rows just like Python!), AND emit `evaluateCustom*` / `checkCustom*` for the caller's custom rows; when emitted from the canonical `data/*.csv`, omit duplicate definitions so canonical witness files stay **100% byte-identical**. *(Alternative Option B: omit `evaluateFrozen*` entirely when emitting from a custom CSV.)*
