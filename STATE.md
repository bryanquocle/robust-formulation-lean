# Project State

- **Current Phase:** Phase 3 audit handoff ready for Gemini review, then Claude remediation
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** Passing (20 jobs, includes `Phase2Regressions` and generated `Witnesses`), zero `sorry`s, zero warnings
- **`#print axioms` (`AxiomAudit.lean`, 34 theorems):** only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no `native_decide`, no `ofReduceBool`
- **Python:** `python -m unittest python/test_solve_and_emit.py` 18/18 OK with scipy (Anaconda scipy 1.7.1); 16 + 2 skipped without scipy
- **Solver run:** set PATH to include `anaconda3`, `anaconda3\Library\bin`, `anaconda3\Library\mingw-w64\bin`, then `anaconda3\python.exe python/solve_and_emit.py` (regenerates `Witnesses.lean` byte-identically; no `pip install` was needed)

## Phase 3 Results (exact, kernel-checked, epsilon = 0)
- **Case A (USD per kg raw mix, joint COA and yield uncertainty):** Robust optimum 75400032293/20200000000 = $3.732675/kg; nominal (COA `_nom`, Y = 0.90) 25014841/8125000 = $3.078750/kg; **Price of Robustness 171720758689/262600000000 = $0.653925/kg** (~21%). Robust blend `verified`; cheapest of all blends meeting `RobustEndpoints`.
- **Case B:** Nominal-optimal blend (28.2% beef, 42.6% pork) is compliant at nominal COA/yield but `indeterminate` robustly; explicit in-box lot (fat at COA max, Y = 0.88) breaks finished fat <= 30% (9 CFR 319.180(a)).
- **Case C:** Meat protein COA lower bounds widened (beef 0.08, pork 0.05): verified `checkFarkasIneq` ray on `buildRobustLP` -> `evaluateWithFarkas = .infeasible`; no blend passes the specified widened independent box.
- **Case D:** Meatless slurry valid input, `indeterminate`, failing meat floor, 2% SPI cap and 318.22(b) branch 2 independently; not `infeasible`.
- **Tamper (RT-07):** Entry (8, pork) of the canonical LP altered by +0.10; its optimal certificate checks on the tampered matrix but `checkRobustOptimal` (canonical matrix) rejects it, and the tampered blend is `indeterminate`.

## Phase 3 Commits (for Gemini)
- `97c4ae0` Lean: `buildRobustLP`, `buildNominalLP`, bridge theorems, `evaluateWithFarkas`, `evaluate_infeasible_sound`
- `6e27706` Python: roleGroupValid mirror, HiGHS + exact basis reconstruction, emitter, tests
- `0fc84a6` Lean: generated `Witnesses.lean` (Cases A-D + tamper)
- `aa20710` STATE.md + DECISIONS.md

## Phase 3 adversarial audit
- [Findings and dispositions requested](audits/phase-3/Phase3-Handoff.md) · [Baseline replay](audits/phase-3/replay.py)
- P3-01 through P3-08 reproduced on aa20710 with SciPy 1.7.1 and 1.15.3. Run `python audits/phase-3/replay.py` after `lake build`. Success reproduces baseline issues.
- With SciPy 1.15.3, 17/18 unit tests pass. The nominal dual differs in the emission comparison. Both certificates compile with identical costs.

## Next 3 Actions
1. Gemini reviews the eight findings and cross-version result, then logs dispositions in DECISIONS.md.
2. Claude implements accepted fixes and regression tests under AGENTS.md.
3. Gemini verifies the fixes before Bryan decides on Phase 4 and publication.

## Active Blockers
- No blocker to review. Audit dispositions pending.
