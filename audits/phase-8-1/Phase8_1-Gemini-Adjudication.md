# Phase 8.1 (`Track E`) Gate 3: Independent Adjudication & Operational/Scientific Review

**Date:** 2026-12-15
**Reviewer:** Gemini (Independent Mathematical Auditor, Humanitarian-Nutrition Reviewer, Food-Safety Regulatory Analyst & Integration Lead)
**Audited Commit:** `b8cdf38ca8b1d72ea8413f43cb0c026dfc70580e` (`Phase 8.1 Gate 3: audit operational guardbands, exact cliffs and Python parity`)
**Implementation Baseline:** `aeec95418e056972c403974da6f3a2c68ed60084` (freeze `7099575`)
**Artifacts Reviewed:** `audits/phase-8-1/Phase8_1-Handoff.md`, `audits/phase-8-1/Phase8_1Attack.lean`, `SPEC.md §12`, `audits/phase-8-1/Phase8_1-Spec-and-Handoff.md`, `RobustFormulation/BioOperational.lean`, `RobustFormulation/Phase8_1Witnesses.lean`, `RobustFormulation/Phase8_1Regressions.lean`, `data/biosecurity_ration_stocks.csv`, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`

---

## 1. Executive Assessment

- **Lean Kernel Soundness (INTACT):** Zero false `.verified` or `.infeasible` verdicts exist in Lean on valid inputs. Zero `sorryAx`, zero `ofReduceBool`, zero `native_decide`, zero Mathlib dependencies. All `1,048` audited theorems use standard axioms only (`[propext, Classical.choice, Quot.sound]`). All `49` frozen Phase 1–8 benchmarks and all `9` Phase 8.1 (`Track E`) targets stand untouched and exact.
- **Why Phase 8.1 Is Held for Gate 3 Remediation:** ChatGPT's Gate 3 audit exposed two high-severity defects in the **Python witness-emission pipeline and exact-rational preflight** (`P81-01`, `P81-02`, generalized by Gemini to `P81-G01`) plus four blocking Python input-contract bugs (`P81-03a–d`):
  1. **Unconditional Deployability Emission (`P81-01`):** `run_pipeline_phase8_1` (`python/solve_and_emit.py:5379-5386,5429-5438`) computes `res5_deploy` and `guard_deploy` without checking them before writing `Phase8_1Witnesses.lean`. On a synthetic donated-reserve CSV (`microbial_protein` cost `4.80 -> 0`), `res5_scale_x[2] = 0 < τ[2] = 1/1000`, so `res5_deploy` is `False`, yet the generator emits an unprovable `theorem res5_scale_deployable ... := by decide +kernel`.
  2. **Mixed `float`/`Fraction` Loss of Precision (`P81-02` + `P81-G01`):** Passing `min_kcal = 2100.0` (`float`) into `tighten_bio_op_limits` (`python/solve_and_emit.py:5192`) adds an exact `Fraction` margin (`25.247755 + 10^-16`) to a `float`, rounding away `10^-16` so Python `check_bio_op_depot_batch` returns `True` (`slack = 0`) while exact Python and Lean return `False` / `.indeterminate` (`slack = -1/9500000000000000`). Uniform strict `_op_rat` coercion rejecting `float`, `bool`, and non-finite `Decimal` eliminates float contamination across all Phase 8.1 Python entry points (`P81-G01`).
  3. **Python Scale/Diagnostic/Boolean Contract Gaps (`P81-03a–d`):** `check_bio_op_scale_deployable` (`python/solve_and_emit.py:5285-5291`) skips `bio_stocks_valid` (returning `True` on empty/mismatched caps and `[None]*7` stocks); `bio_op_failed_rows` (`5273-5282`) fails to reject negative amounts; `bio_margins_valid` / `bio_op_spec_valid` (`5157-5174`) raise `OverflowError` on `float("inf")` / `Decimal("Infinity")` instead of returning `False`; and `bool` (`False`) coerces to `Fraction(0)` in `masses`/`caps`/`xs`.

---

## 2. Independent Reproduction Summary (`b8cdf38`)

| Check | Outcome | Observed Result |
| :--- | :--- | :--- |
| `git show --stat b8cdf38` | **PASS** | Modified/added only `audits/phase-8-1/Phase8_1-Handoff.md` (`266` lines) and `audits/phase-8-1/Phase8_1Attack.lean` (`118` lines); clean working tree; zero edits to production/frozen files |
| `lake build` | **PASS** | `62` jobs, exit `0`, `0` warnings |
| `AxiomAudit.lean` | **PASS** | Exit `0`, `1,048` theorems (`932 + 116`), standard axioms only (`0` `sorryAx` / `ofReduceBool` / `trustCompiler` / `native_decide`) |
| `audits/phase-8-1/Phase8_1Attack.lean` | **PASS** | Exit `0`; all executable Lean witnesses and boundary examples compiled cleanly |
| `python -m unittest python/test_solve_and_emit.py` | **PASS** | `160/160` OK, `0` skips in `134.788s` (Anaconda Python `3.9.7` / SciPy `1.7.1`) |
| `Phase8_1-Handoff.md` Python replay | **PASS** | Exit `0` (`Gate 3 replay passed`); stock vertex counts `[45, 43, 48, 5, 5, 6, 56]`; Baseline cliff `0.01784592573600578` (`70` subsets); Rescue cliff `0.09859634208031721` (`70` subsets); Guarded/Unbuffered exact limits reproduced |
| Witness byte-identity (`7/7` files) | **PASS** | `Witnesses` `5d565cfb`, `Phase4` `141f3fbb`, `Phase5` `edbce171`, `Phase6` `e2ab8d82`, `Phase7` `d24db049`, `Phase8` `10e2d844`, `Phase8_1` `95241b66` (`IDENTICAL=True` on all `7`) |

---

## 3. Complete Disposition Matrix (`P81-01`–`P81-08` & `P81-G01`)

| ID | ChatGPT Sev. | Gemini Sev. | Disposition | Blocking Phase 8.1? | Track | Benchmark / Theorem Change? |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **`P81-01`** | High | **High** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No benchmark/Lean theorem change; gate Python pipeline before emit + fix test line `2256` |
| **`P81-02`** | High | **High** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No; strict `_op_rat` rejects `float` in `BioLimits` / arithmetic |
| **`P81-G01`** | *(Gemini)* | **Medium** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No; extend strict `_op_rat` across ALL Phase 8.1 Python numeric inputs (`unbuffered_op_spec`, `BioDepotSpec`, `caps`/`xs`/`masses`, `BioCommodity`) |
| **`P81-03a`** | Medium | **Medium** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No; `check_bio_op_scale_deployable` enforces full `_op_stocks_valid` & exact `len` |
| **`P81-03b`** | Medium | **Medium** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No; `bio_op_failed_rows` raises `ValueError` on negative `x` |
| **`P81-03c`** | Medium | **Low** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No; `bio_margins_valid` / `bio_op_spec_valid` return `False` (never `OverflowError`) on non-finite inputs |
| **`P81-03d`** | Medium | **Low** | **`ACCEPT — BLOCKING`** | **Yes** | A, C | No; `_op_rat` / `_op_fracs` reject `bool` (`ValueError` in sequences, `False` in Boolean validators) |
| **`P81-04`** | Low | **Low** | **`ACCEPT — DOCUMENTATION`** | No | B, C | No; document ASCII `bioTrimName` boundary & module-relative Tier 3; split notes-only provenance banner |
| **`P81-05`** | High (op.) | **Advisory (op.)** | **`ACCEPT — DOCUMENTATION`** | No | B, C | No; document both guarded and unbuffered survival limits + blend-homogeneity external validation |
| **`P81-06`** | Medium | **Medium** | **`ACCEPT — DOCUMENTATION`** | No | B | No benchmark/Lean logic change; replace `"statutory"` -> `"unbuffered project profile"`, clarify FAO FNP 77 Ch. 2/3 assay basis |
| **`P81-07`** | Low | **Low** | **`ACCEPT — DOCUMENTATION`** | No | B | No; clarify `RealizesBio` and `checkBioOpValid` preconditions in `BioOperational.lean` docstrings |
| **`P81-08`** | Info | **Info** | **`ACCEPT — NONBLOCKING`** | No | C | No; preserve 8-row published rays, add 6-row shared compact ray + exact survival witnesses to `Phase8_1Regressions.lean` |

---

## 4. Detailed Finding-by-Finding Adjudications

### `P81-01` — Custom CSV Can Emit an Unprovable `res5_scale_deployable` Theorem (`ACCEPT — BLOCKING`)
- **Reproduction & Locations:** Verified via replay (`Phase8_1Attack.lean:7-17` and Python `Source()` replay). Locations: `python/solve_and_emit.py:5370,5376-5386,5429-5438,5570-5573,5619-5622`; `RobustFormulation/BioOperational.lean:756-761,885-899`; `RobustFormulation/Phase8_1Witnesses.lean:127-137`.
- **Root Cause & Analysis:** `run_pipeline_phase8_1` records booleans `res5_deploy` and `guard_deploy` but never asserts them before emitting `theorem res5_scale_deployable ... = true` and `theorem op_scale_deployable ... = true`. Setting `microbial_protein` price to `0` produces a valid LP optimum (`90011591/273600000`) with `lentil = 0 < τ[2] = 1/1000`, so Lean's kernel correctly rejects `res5_scale_deployable` and rejects its scaled depot sheet as `.invalid`.
- **Severity & Impact:** **High** on generator reliability (custom CSV path). Lean soundness is unaffected (`decide +kernel` catches invalid emission at compile time). Also verified ChatGPT's secondary catch at `python/test_solve_and_emit.py:2256`: `test_nine_exact_targets` checks `res5_scale_x` against `DEFAULT_BIO_DEPOT.taus` (slot 6 `= 0`) instead of `RESILIENT_DEPOT.taus` (slot 6 `= 1/5000`).
- **Required Remediation (Track A/C):** Gate emission on both `res5_deploy` and `guard_deploy` **before** opening/writing `emit`, raising `ValueError` naming the scenario (`res5_scale` or `guard_scale`) and failing bin indices (while preserving any existing file at `emit`). Fix `test_solve_and_emit.py:2256` to assert `se.RESILIENT_DEPOT.taus` (and assert `guard_x` as well).

### `P81-02` & `P81-G01` — Mixed `float`/`Fraction` Precision Loss & Exact-Rational Input Discipline (`ACCEPT — BLOCKING`)
- **Reproduction & Locations:** Verified `Phase8_1Attack.lean:19-26` (`edge` slack `-1/9500000000000000`, `.indeterminate`) and replay (`check(R(L, min_kcal=2100.0), C, o, S, D, M) == True` vs `check(L, C, o, S, D, M) == False` for `margin_kcal = Q("25.247755") + Q(1, 10**16)`). Locations: `python/solve_and_emit.py:4110-4116,5143-5209,5285-5347`.
- **Root Cause & Analysis:** Python evaluates `2100.0 + Fraction(...)` in IEEE-754 binary64 float, discarding the `10^-16` excess. Conversely, exact `Fraction(float_val)` converts `0.05` into `3602879701896397/72057594037927936 != 1/20`. Gemini expands this to **`P81-G01`**: the same coercion hole exists across `unbuffered_op_spec`, `BioDepotSpec` (`batch_persons`, `taus`), `caps`/`xs`/`masses`, and `BioCommodity` fields inside Phase 8.1 entry points.
- **Required Remediation (Track A/C):** Define Phase 8.1 exact-rational helpers `_op_rat(v, label)`, `_op_fracs(x, label)`, `_exact_bio_limits(lim)`, `_op_depot_valid(ss, depot)`, `_op_commodity_exact(s)`, and `_op_stocks_valid(lim, caps, ss)` that **reject `float`, `bool`, non-finite `Decimal`, and non-numeric types** while accepting `Fraction`, non-`bool` `int`, and finite `Decimal`. Boolean validators return `False` on invalid `BioLimits`/`BioOpSpec`/`BioDepotSpec`/`BioCommodity` shapes; sequence coercions (`_op_fracs`) raise `ValueError` on bad elements (`bool`, `float`, `str`, `None`) matching existing `["x"]*7` tests. Leave frozen Phase 1–8 functions untouched.

### `P81-03a–d` — Python Scale Preflight, Negative Diagnostics, Non-Finite Booleans, `bool` Coercion (`ACCEPT — BLOCKING`)
- **Reproduction:** Independently verified all four sub-issues in replay (`check_bio_op_scale_deployable` returning `True` on `cf ∈ ((), C[:-1], C+(1,))` and `[None]*7`; `bio_op_failed_rows` returning `[]` on `x[4] = -10^-6`; `bio_op_spec_valid(R(O, fib_max=inf))` raising `OverflowError`; `False` in `masses` treated as `Fraction(0)`). Note: Lean `checkBioOpScaleDeployable` rejects `[]` caps (`Phase8_1Attack.lean:29-30`), confirming Python diverged from Lean.
- **Dispositions & Fixes (Track A/C):**
  - `P81-03a` (Medium): Require `_op_stocks_valid(lim, caps, ss)` + `bio_op_valid(lim, caps, op)` + `_op_depot_valid(ss, depot)` + `len(xs) == len(ss)` in `check_bio_op_scale_deployable`. Keep docstring clear that optimality comes from `solve_exact` + Lean.
  - `P81-03b` (Medium): `bio_op_failed_rows` must raise `ValueError` if any `x < 0` before computing row slacks.
  - `P81-03c` (Low): `bio_margins_valid` / `bio_op_spec_valid` catch all non-rational/non-finite/bool/malformed inputs and return `False` cleanly (zero `OverflowError`).
  - `P81-03d` (Low): Reject `bool` via `_op_rat` / `_op_fracs`.

### `P81-04` — Identifier & Provenance Boundaries (`ACCEPT — DOCUMENTATION`)
- **Reproduction:** Confirmed `Phase8_1Attack.lean:36-40` (`U+00A0` wheat name passes Tier 2 in Lean & Python while `validate_bio_csv` rejects it) and `Notes()` notes-only CSV produces equal `BioCommodity` tuples so `run_pipeline_phase8_1` emits `"from data/biosecurity_ration_stocks.csv."` even for a notes-modified source.
- **Disposition:** ASCII-only `bioTrimName` is intentional for Lean kernel reducibility (`Phase 7 P7-07`, `Phase 8 P8-11`). Document the direct-record hygiene boundary and module-relative meaning of `checkFrozenOpDepotSheet` (Tier 3 allows any valid `0.1 kg`-grid sheet over frozen `stocks7`, and in custom emitted modules `stocks7` binds caller stocks). In `run_pipeline_phase8_1`, keep canonical `"data/biosecurity_ration_stocks.csv"` when `csv_path.read_bytes() == BIO_CSV.read_bytes()` (byte-identical on `BIO_CSV`), distinguish notes-only custom CSVs (`matches FROZEN_BIO_STOCKS data contract; source differs from data/biosecurity_ration_stocks.csv`), and retain `CUSTOM CSV, differs from FROZEN_BIO_STOCKS` when data differs.

### `P81-05` — Guardband Headroom & Demixing Sensitivity (`ACCEPT — DOCUMENTATION`)
- **Reproduction & Exact Survival Ledger:** Confirmed `Phase8_1Attack.lean:42-59` (`decide +kernel`) and Python replay exact numbers:

| Profile | Exact Admissible `α` Interval | Max Symmetric `δ_p` | Max Common `τ` Multiplier | Bottleneck |
| :--- | :--- | :--- | :--- | :--- |
| **Guarded** (`defaultBioOpSpec`) | `[21250000/22371029, 14250/13571]` | `679/13571` (`≈ 5.003316%`) | `609883/607602` (`≈ 1.003754×`) | DON upper (`δ_p`); Row 3 protShare (`τ`: `2281/471555 kg ≈ 4.84 g` oil/batch) |
| **Unbuffered** (`op5`) | `[21000000/22371029, 15000/13571]` | `1371029/22371029` (`≈ 6.128592%`) | `7288245/2238694` (`≈ 3.255579×`) | Energy lower (`δ_p`, `τ`) |

- **Adjudication:** Narrow guarded slack (`4.84 g` oil/batch, `0.1 kg` corn/lentil above `marginCapKg`) is mathematically expected at a guardbanded LP corner (`opGuardDepotSheet` `600.7 kg`); what matters physically is the **purchased margin above the unbuffered Sphere 2018 planning target** (`±6.13%` portions, `3.26×` depot weighing tolerances). The constructed `0.2 g` premix-flour exchange (`576.0553 -> 544.0553 µg < 550 µg`) violates the **homogeneous batch-mixing TCB premise**. Retain the frozen sheet unchanged, document both survival tables in `Phase8_1Witnesses.lean`, and require external physical mixing/portion homogeneity validation before field deployment.

### `P81-06` — Overstated `"statutory"` Terminology & FAO FNP 77 Scope (`ACCEPT — DOCUMENTATION`)
- **Reproduction:** Confirmed `op5` is called `"statutory"` at `BioOperational.lean`, `Phase8_1Witnesses.lean:43,208`, `Phase8_1Regressions.lean:122,128`, and `solve_and_emit.py:5480,5644`. Sphere Handbook 2018 Appendix 6 (`550 µg`, `10%` protein, `17%` fat, `2,100 kcal`) is voluntary humanitarian population-planning guidance, not a statute or individual clinical standard. Likewise, [FAO FNP 77 Ch. 3](https://www.fao.org/4/y5022e/y5022e04.htm) derives `2.0 kcal/g` (`8.0 kJ/g`) from an assumed `70%` fermentability convention, and [Ch. 2](https://www.fao.org/4/Y5022E/y5022e03.htm) distinguishes available carbohydrate from total carbohydrate by difference. At `fibMax = 2002`, `opGuardDepotSheet` fails guarded row 3 (`-2604187/10^9`), which is outside the modeled `[0, 2000]` domain.
- **Remediation (Track B):** Replace `"statutory"` with `"unbuffered project profile"` / `"unbuffered Sphere 2018 planning profile"` in `LEAN_TEMPLATE_P8_1`, `Phase8_1Regressions.lean`, and `BioOperational.lean`; document the available-carbohydrate assay basis and FAO FNP 77 Ch. 3 `70%`-fermentability origin of `2,000 kcal/kg`.

### `P81-07` — Raw Predicates Preconditions (`ACCEPT — DOCUMENTATION`)
- **Reproduction:** Confirmed `Phase8_1Attack.lean:66-98`: unguarded `BioPortionCompliant` accepts `⟨1, 1, 0, 0, 0⟩` when `RealizesBio` is withheld, and `BioOpSlabCompliant` holds vacuously for `fibMax = -1` when `checkBioOpValid` is withheld. Neither bypasses any end-to-end soundness theorem (`evaluateBioOp_verified_sound`, `checkBioOpSlabOptimal_sound`, `checkBioOpDepotBatch_sound`). Add brief docstring warnings noting that standalone callers must supply `RealizesBio`/`RealizesTr` and `checkBioOpValid`.

### `P81-08` — Compact 6-Row Farkas Certificates & Exact Cliff Breakpoints (`ACCEPT — NONBLOCKING`)
- **Reproduction:** Confirmed `Phase8_1Attack.lean:100-108` and exhaustive `70`-subset branch search: `[2, 3, 8, 12, 13, 17]` with integer ray `[17465, 173600, 221474, 14098310, 129153660, 394770425]` certifies both Baseline `±2%` and Rescue `±10%` infeasible, and is support-minimal. Verified exact quadratic roots (`Baseline: 1.7845925736%`, `Rescue: 9.8596342080%`). Retain published 8-row HiGHS rays unchanged; add `shortRay` and note tested points vs exact cliff thresholds in `Phase8_1Regressions.lean`.

---

## 5. Scientific, Mathematical & Operational Assurance Matrix

| Assurance Layer | Established by Lean (`BioOperational.lean`) | Assumed / Trusted Input | External Validation Required |
| :--- | :--- | :--- | :--- |
| **Mathematical feasibility & LP optimality (`ε = 0`)** | `checkBioOpSlabOptimal_sound`, `checkBioOpScaleOptimal_sound` | Exact input CSV / limits / margins | SciPy solver only untrusted hint; Lean checks primal-dual certificate |
| **Farkas infeasibility** | `bioOpSlabLP_farkas_sound`, `evaluateBioOpWithFarkas_infeasible_sound` | Modeled uncertainty set `[lo, hi]`, `[0, fibMax]`, `±δ_p` | None for modeled polytope |
| **Universal fiber `[0, fibMax]` & `±δ_p` portions** | `bioOp_fiber_*_mono`, `bioOp_portion_*_div`, `bioOpSlabRobust` | Available carbohydrate separated from total fiber; homogeneous mixing | Lab carbohydrate assay method; batch mixer CV% / premix uniformity |
| **Depot weighing & scale-to-depot deployability** | `checkBioOpScaleDeployable_implies_depot`, `checkBioOpDepotBatch_sound` | Hopper tolerances `±Pτ` calibrated; closed chute `τ = 0` obeyed | Scale calibration certs & SOP enforcement |
| **Humanitarian nutrition & toxin scope** | Encoded inequalities match `Lsphere` (`550 µg`) & parent-DON `60 µg` | Sphere 2018 adult planning target; parent-DON only; COA boxes | Clinical/vulnerable-group review; `3/15-Ac-DON` & `DON-3-G` screening; COA honesty |

---

## 6. Phase 8.1 Closure Conditions

Phase 8.1 closes upon completion of `audits/phase-8-1/Phase8_1-Claude-Remediation.md`:
1. All **Track A** blocking Python pipeline & `_op_rat` exact-rational parity fixes (`P81-01`, `P81-02`, `P81-G01`, `P81-03a–d`) implemented with full regression tests (`test_solve_and_emit.py:2256` fixed).
2. All **Track B** documentation/terminology corrections (`"statutory"` removed, FAO FNP 77 & Sphere 2018 planning scope, headroom tables, provenance split) and **Track C** Lean/Python regressions (`Phase8_1Gate3`) passing.
3. Full Lean/Python verification green (`62` jobs `0` warnings, `AxiomAudit.lean` standard axioms only, `Phase5–8Attack` unchanged, Python `0` skips, **all 7 witness files byte-identical** and **all 49 Phase 1–8 witness hashes unchanged**, `Phase8_1Witnesses.lean` benchmarks identical).
