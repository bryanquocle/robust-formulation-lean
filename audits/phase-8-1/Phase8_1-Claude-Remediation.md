# Phase 8.1 (`Track E`) Gate 3: Claude Code Remediation Handoff

**Date:** 2026-12-15
**From:** Gemini (Independent Auditor & Architect)
**Baseline:** `b8cdf38` (`Phase 8.1 Gate 3` audit commit on top of `aeec954`; spec freeze `7099575`)
**Adjudication Reference:** `audits/phase-8-1/Phase8_1-Gemini-Adjudication.md`
**Toolchain:** `leanprover/lean4:v4.36.0` (core only, zero Mathlib, zero `sorry`/`admit`/`native_decide`/`ofReduceBool`, standard axioms only); Python `C:\Users\bryan\anaconda3\python.exe` (**Python `3.9.7`**, SciPy `1.7.1`)

---

## 1. Permitted vs. Frozen Files

- **MAY MODIFY:**
  - `python/solve_and_emit.py` (**Phase 8.1 block only**, lines `~5100–5710` & helper scope local to Phase 8.1; zero edits to frozen Phase 1–8 helpers/templates)
  - `python/test_solve_and_emit.py` (**Phase 8.1 block only**: fix line `2256` + add `Phase8_1Gate3` unit tests; keep all earlier tests intact)
  - `RobustFormulation/BioOperational.lean` (**docstrings only** — zero definition, type, or theorem signature changes; continue importing ONLY `SlabCore`, `Checker`, `BiosecurityRation`)
  - `RobustFormulation/Phase8_1Witnesses.lean` (**ONLY via** `& "C:\Users\bryan\anaconda3\python.exe" python/solve_and_emit.py --emit-phase8-1 RobustFormulation/Phase8_1Witnesses.lean`; docstring/comment-level updates only — zero constant, certificate, or benchmark theorem changes)
  - `RobustFormulation/Phase8_1Regressions.lean` (comment/docstring updates + new `namespace Phase8_1Gate3` regressions)
  - `RobustFormulation/AxiomAudit.lean` (append `#print axioms` entries for new `Phase8_1Gate3` theorems only)
  - `STATE.md` (`< 60` lines), `DECISIONS.md`
- **MUST PRESERVE UNTOUCHED (`git diff 7099575 HEAD` MUST BE EMPTY):**
  - `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, `BiosecurityRation.lean`
  - All Phase 1–8 Lean modules (`BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `DairyStandardization`, `CpgLabeling`, `Witnesses`, `Phase4..8Witnesses`, `Phase2..8Regressions`)
  - `SPEC.md` and all `data/*.csv` (`data/biosecurity_ration_stocks.csv` stays frozen)
  - All `audits/**` (`Phase8_1Attack.lean` and `Phase8_1-Handoff.md` stay immutable historical baseline evidence)
- **Invariant Numerical Targets:** Preserve ALL **49 frozen Phase 1–8 benchmarks** AND ALL **9 Phase 8.1 targets** identically. Do **not** push to GitHub. Hand back to Gemini for final closeout audit.

---

## 2. Prioritized Implementation Plan

### Track A — Blocking Python Pipeline & Exact-Rational Preflight (`Priority 1`)

#### Task A1 (`P81-01`): Gate `run_pipeline_phase8_1` on Scale Deployability & Fix Test Line `2256`
- **Files:** `python/solve_and_emit.py` (`5354–5440`), `python/test_solve_and_emit.py` (`2256`)
- **Required Behavior:**
  1. In `run_pipeline_phase8_1`, **before opening/writing `emit`**, check both `res5_deploy` and `guard_deploy`.
  2. If either is `False`, raise `ValueError` naming the failing scenario (`res5_scale` and/or `guard_scale`) and failing bin index/indices (where `x[j] < tau[j]` or `tau[j] == 0 and x[j] != 0`, or empty total mass `sum(x) <= 0`), **without creating or overwriting `emit`**.
  3. Preserve canonical emission identically on `data/biosecurity_ration_stocks.csv`.
  4. In `python/test_solve_and_emit.py:2256`, fix `se.DEFAULT_BIO_DEPOT.taus` -> `se.RESILIENT_DEPOT.taus`, and assert `o["guard_x"]` satisfies `x >= t` against `se.RESILIENT_DEPOT.taus` as well.

#### Task A2 (`P81-02`, `P81-G01`, `P81-03a–d`): Exact-Rational Discipline & Fail-Closed Preflight Across All Phase 8.1 Python Entry Points
- **Files:** `python/solve_and_emit.py` (Phase 8.1 block)
- **Required Helpers (local to Phase 8.1 block):**
  1. `_op_rat(v, label: str = "value") -> Fraction`:
     - Reject `bool` (`isinstance(v, bool)`), `float` (`isinstance(v, float)`), `None`, strings, or any object outside `(Fraction, int, Decimal)` with `ValueError`.
     - For `Decimal`, reject non-finite values (`not v.is_finite()`, e.g. `Infinity`, `-Infinity`, `NaN`) with `ValueError`.
     - Return `Fraction(v)`.
  2. `_op_fracs(x, label: str) -> tuple`:
     - Call `_bio_seq(x, label)`, then convert every element with `_op_rat(v, label)` (rejects `bool`, `float`, `NaN`/`Infinity`, `"x"` cleanly with `ValueError`).
  3. `_exact_bio_limits(lim)` -> `BioLimits`:
     - Verify `isinstance(lim, BioLimits)` and convert all 13 `BioLimits.__slots__` fields via `_op_rat`; return normalized `BioLimits` (or raise `ValueError`).
  4. `_op_depot_valid(ss, depot) -> bool`:
     - Verify `isinstance(depot, BioDepotSpec)` and `isinstance(depot.taus, (tuple, list))`; validate `batch_persons` and every `tau` with `_op_rat` (`False` on `bool`/`float`/non-finite/malformed); check `batch_persons > 0`, `len(taus) == len(ss)`, and `all(t >= 0)`.
  5. `_op_commodity_exact(s) -> bool` and `_op_stocks_valid(lim, caps, ss) -> bool`:
     - Require `bio_commodity_shape_valid(s)` AND verify every coordinate (`comp` intervals, `residual`, `traces`, `cost`) passes `_op_rat` (rejects `bool`/`float`/non-finite cleanly with `False` — note `isinstance(False, int)` is `True` in Python!).
     - Validate `lim` via `_exact_bio_limits(lim)` (`False` on `float`/`bool`/bad type), `caps` via `_op_fracs` (`ValueError` only on non-sequence or non-rational element; wait—for Boolean validators, confirm contract: `check_*` returns `False` on `float`/`bool` scalar fields like `BioLimits(min_kcal=2100.0)` and `BioOpSpec(fib_max=inf)` without raising `OverflowError`/`TypeError`, while `_op_fracs` raises `ValueError` on `["x"]*7` and `[..., False, ...]` matching existing `test_rejects_strings_and_non_iterables` expectations!).
- **Entry Points to Wire:**
  1. `unbuffered_op_spec(fib_max, delta_p)`: coerce both with `_op_rat` (reject `float`/`bool`/`inf` with `ValueError`).
  2. `_margin_values`, `bio_margins_valid`, `bio_op_spec_valid`: use `_op_rat`; `bio_margins_valid` and `bio_op_spec_valid` catch `ValueError`/`TypeError` and ALWAYS return `bool` (`False` on `float("inf")`, `Decimal("Infinity")`, `Decimal("NaN")`, `float`, `bool`, wrong shape — never `OverflowError`).
  3. `tighten_bio_caps`, `tighten_bio_op_limits`: use `_op_fracs`, `_op_rat`, `_exact_bio_limits`; raise `ValueError` if invalid/non-rational (`min_kcal = 2100.0` raises `ValueError`).
  4. `bio_op_valid(lim, caps, op)`: check `_exact_bio_limits(lim)` (`False` on invalid), `_op_fracs(caps)` (note: keep `ValueError` on non-sequence `"0.35"`/`["x"]*7`/`bool`, or catch float limits cleanly as `False`), `bio_op_spec_valid(op)`, tightened bounds, and tightened non-negative caps.
  5. `bio_op_rows`, `require_bio_op`, `build_bio_op_lp`, `build_bio_op_scale_lp`: enforce `_exact_bio_limits`, `_op_fracs`, `_op_stocks_valid`, `_op_depot_valid`, exact `len` equality (all coefficients/RHS/slacks are exact `Fraction`).
  6. `bio_op_failed_rows`: after `require_bio_op` and `len(xs) != len(ss)` check, also **raise `ValueError` if `any(x < 0 for x in xs)`** (`P81-03b`).
  7. `check_bio_op_scale_deployable(lim, caps, op, ss, depot, xs)`: **require `_op_stocks_valid(lim, caps, ss)` AND `bio_op_valid(lim, caps, op)` AND `_op_depot_valid(ss, depot)` AND `len(xs) == len(ss)`** before checking `sum(xs) > 0` and `tau_j <= x_j` / closed-bin condition (`P81-03a`). Note in docstring: checks all Lean `checkBioOpScaleDeployable` side conditions on inputs + primal vector `xs`; LP optimality is certified by `solve_exact` + Lean.
  8. `evaluate_bio_op`, `bio_op_depot_inputs_valid`, `bio_op_depot_slacks`, `bio_op_depot_failures`, `check_bio_op_depot_batch`, `check_designated_op_depot_batch`, `check_frozen_op_depot_sheet`: normalize limits/spec/depot/stocks/caps/masses through `_op_rat`/`_op_fracs`/`_exact_bio_limits`/`_op_stocks_valid`/`_op_depot_valid` (`P81-02`, `P81-G01`, `P81-03d`).

---

### Track B — Documentation, Terminology & Provenance (`Priority 2`, Non-Blocking Content / Spec Hygiene)

1. **Remove `"statutory"` overstatement (`P81-06`):**
   - Replace `"statutory"` with `"unbuffered project profile"` / `"unbuffered Sphere 2018 planning profile"` at:
     - `RobustFormulation/BioOperational.lean:102,512` (docstring text only)
     - `python/solve_and_emit.py:5479,5644` (`LEAN_TEMPLATE_P8_1`, regenerating `Phase8_1Witnesses.lean:43,208`)
     - `RobustFormulation/Phase8_1Regressions.lean:122,128`
2. **Document FAO FNP 77 Ch. 2/3, Survival Headroom & TCB Premise (`P81-05`, `P81-06`, `P81-07`):**
   - In `BioOperational.lean` docstrings and `LEAN_TEMPLATE_P8_1` header/docstrings:
     - Clarify that `2,000 kcal/kg` is FAO FNP 77 Ch. 3's general `2.0 kcal/g` factor (assuming `70%` fermentability), not an empirical ceiling for all fibers, and that `avail_carb` follows FAO FNP 77 Ch. 2 available-carbohydrate separation rather than total carbohydrate by difference.
     - Clarify that `opGuardDepotSheet` (`600.7 kg`) clears the guarded profile up to `±5.003316%` portions / `1.003754×` `τ` (4.84 g oil headroom on row 3), while clearing the unbuffered Sphere 2018 planning profile up to `±6.128592%` portions / `3.255579×` `τ`, contingent on unmodeled homogeneous batch mixing (external premix/portion uniformity verification required).
     - Add brief docstring notes on `BioPortionCompliant` (`BioOperational.lean:191-220`) and `BioOpSlabCompliant` (`294-305`) stating that standalone callers must supply `RealizesBio`/`RealizesTr` and `checkBioOpValid` (already discharged by every end-to-end soundness theorem).
3. **Identifier & Provenance Precision (`P81-04`):**
   - Document in `BioOperational.lean` (`checkDesignatedOpDepotBatch`) and `LEAN_TEMPLATE_P8_1` (`checkFrozenOpDepotSheet`) that Tier 2 `bioTrimName` trims ASCII whitespace only for kernel reduction (CSV ingestion `validate_bio_csv` enforces Unicode hygiene) and `checkFrozenOpDepotSheet` certifies any valid `0.1 kg` grid sheet against this module's `stocks7`.
   - In `run_pipeline_phase8_1` (`solve_and_emit.py:5418-5422`): read caller CSV text via `with csv_path.open("r", encoding="utf-8", newline="") as h: raw_csv = h.read()` (works on both `Path` and `StringIO` test mocks!) and compare against `BIO_CSV.read_text(encoding="utf-8")`:
     - Identical text + identical `FROZEN_BIO_STOCKS` -> `"data/biosecurity_ration_stocks.csv"` (preserves byte-identity on `BIO_CSV`).
     - Different source text (e.g. `notes` edit) + identical `FROZEN_BIO_STOCKS` -> `f"{csv_path.name} (matches FROZEN_BIO_STOCKS data contract; source differs from data/biosecurity_ration_stocks.csv)"`.
     - Different stock data -> keep `"CUSTOM CSV, differs from FROZEN_BIO_STOCKS..."`.

---

### Track C — Gate 3 Regressions, Verification & Closeout Prep (`Priority 3`)

1. **Lean Regressions (`RobustFormulation/Phase8_1Regressions.lean` + `AxiomAudit.lean`):**
   - Add `namespace Phase8_1Gate3` in `Phase8_1Regressions.lean` (note `Phase8_1Witnesses` already stays clean) containing `decide +kernel` proofs for:
     - Shared 6-row compact Farkas ray `[0, 0, 17465, 173600, 0, 0, 0, 0, 221474, 0, 0, 0, 14098310, 129153660, 0, 0, 0, 394770425]` certifying BOTH Baseline `±2%` and Rescue `±10%` `.infeasible` (`P81-08`), noting `±2%` and `±10%` are tested infeasible points beyond exact breakpoints (`1.784593%`, `9.859634%`).
     - Exact one-axis guarded and unbuffered survival boundary regressions matching `Phase8_1Attack.lean` (`679/13571`, `1371029/22371029`, `609883/607602`, `7288245/2238694` passing; `+ 1/10000000` failing).
   - Append `#print axioms` entries for every new `Phase8_1Gate3` theorem in `RobustFormulation/AxiomAudit.lean`.
2. **Python Unit Tests (`python/test_solve_and_emit.py`):**
   - Fix line `2256` (`se.RESILIENT_DEPOT.taus`).
   - Add `class Phase8_1Gate3(unittest.TestCase)` covering:
     - `P81-01`: donated-protein CSV (`4.80 -> 0`) raises `ValueError` naming `res5_scale` + offending bin `2`, without overwriting a pre-existing sentinel file at `emit`.
     - `P81-02` / `P81-G01`: `min_kcal = 2100.0` rejected (`False` in `check_bio_op_depot_batch` / `bio_op_valid`; `ValueError` in `build_bio_op_lp` / `bio_op_rows` / `bio_op_depot_slacks`), exact `Fraction` boundary (`25.247755`, `-10^-16`, `+10^-16`), and `unbuffered_op_spec(2000, 0.05)` raises `ValueError`.
     - `P81-03a`: `check_bio_op_scale_deployable` returns `False` on `()`, `C[:-1]`, `C + (1,)`, `[None]*7`, and `BioLimits(min_kcal=2100.0)`.
     - `P81-03b`: `bio_op_failed_rows` raises `ValueError` on negative `x[4] = -Fraction(1, 10**6)` while `evaluate_bio_op` returns `"invalid"`.
     - `P81-03c`: `bio_margins_valid` and `bio_op_spec_valid` return `False` (never raise `OverflowError`) on `float("inf")`, `float("-inf")`, `float("nan")`, `Decimal("Infinity")`, `Decimal("NaN")`, and `True`.
     - `P81-03d`: `False`/`True` in `masses`/`caps`/`xs` raise `ValueError` in `_op_fracs` / `check_frozen_op_depot_sheet` / `check_bio_op_depot_batch`.
     - `P81-04`: notes-only custom CSV emits `"matches FROZEN_BIO_STOCKS data contract; source differs from data/biosecurity_ration_stocks.csv"`; canonical `BIO_CSV` emits `"from data/biosecurity_ration_stocks.csv."`.
     - `P81-08`: compact 6-row ray checks on both Baseline `±2%` and Rescue `±10%` LPs.

---

## 3. Required Verification & Acceptance Criteria

Run after all edits and regeneration:
```powershell
Set-Location C:\Users\bryan\dev\robust-formulation-lean
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build                                         # 62 jobs, 0 warnings, exit 0
lake env lean RobustFormulation/AxiomAudit.lean    # standard axioms only, 0 sorryAx/ofReduceBool/native_decide
lake env lean audits/phase-5/Phase5Attack.lean     # exit 0
lake env lean audits/phase-6/Phase6Attack.lean     # exit 1 (7 expected errors)
lake env lean audits/phase-7/Phase7Attack.lean     # exit 0
lake env lean audits/phase-8/Phase8Attack.lean     # exit 0
lake env lean audits/phase-8-1/Phase8_1Attack.lean # exit 0 (Lean kernel specs unchanged)
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py  # 0 skips
```

Check:
1. All **7 witness files** regenerate byte-identically; Phases 1–8 witness SHA-256 hashes match baseline (`Witnesses` `5d565cfb`, `Phase4` `141f3fbb`, `Phase5` `edbce171`, `Phase6` `e2ab8d82`, `Phase7` `d24db049`, `Phase8` `10e2d844`).
2. `git diff b8cdf38..HEAD` (or `7099575..HEAD`) is empty across `SlabCore`, `Certificates`, `Checker`, `Types`, `BiosecurityRation`, ALL Phase 1–8 modules, `SPEC.md`, `data/*.csv`, and `audits/**`.
3. Every `P81-01`, `P81-02`, and `P81-03` exploit assertion from `Phase8_1-Handoff.md` now **fails closed** (raising `ValueError` or returning `False`), while all benign/regression controls pass.
4. `STATE.md < 60` lines; `DECISIONS.md` updated cleanly; committed on local `main` (do **not** push). Hand back to Gemini for final closeout audit.
