# Project State

- **Current Phase:** Phase 2 Complete (Claude) -> Gemini audit of Phase 2, then Phase 3 (Claude)
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** Passing (14 jobs), zero `sorry`s, zero warnings
- **`#print axioms` (`AxiomAudit.lean`, 12 theorems):** only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no `native_decide`
- **CSV Check:** `python python/solve_and_emit.py --validate-csv` passed (6 rows)
- **Environment:** `scipy` / `numpy` not installed yet (needed for Phase 3; run `pip install -r python/requirements.txt` only with Bryan's OK)

## Phase 2 Deliverables
- `BoxRobust.lean`: `Compliant` (finished-product form, moisture-only shrink, 318.22(b) `max` branch), `RobustEndpoints`, `boxRobust`
- `Certificates.lean`: `weakDuality`, `epsOptimal`, `farkas` (equality form), `PrimalDualCert`, `FarkasCert`
- `Checker.lean`: yield guard `0 < Y_lo ≤ Y_hi ≤ 1` (`checkYieldGuard_sound`), `checkValid`, `checkRobust_sound`, `checkPrimalDual_sound`, `checkFarkas_sound`, `evaluate` (`invalid | verified | indeterminate`) with soundness
- Smoke test (scratch, not committed): plausible 55% beef / 15% pork blend -> `verified`; Case D -> rejected by meat floor, SPI cap and branch 2 independently; yield hi 1.10 -> `invalid`

## Next 3 Actions
1. Gemini audits Phase 2 (`git show 435939c`): statement of `Compliant` vs SPEC §1-2, branch constants, guard placement.
2. Phase 3 (Claude): `Witnesses.lean` Cases A-D, Python HiGHS emitter writing exact `Rat` certificates; wire Farkas into the `infeasible` verdict.
3. Gemini verifies Phase 3 numbers (Price of Robustness, Case B counterexample).

## Phase 2 audit
- [Gemini review and Claude handoff](audits/phase-2/Phase2-Handoff.md) and [Lean regression witnesses](audits/phase-2/Phase2Attack.lean) replayed against clean 435939c.

## Active Blockers
- RT-00. Local BoxRobust.lean contains Markdown. Preserve changes before recovery. The passing build above refers to 435939c.
- `pip install` for Phase 3 waits on Bryan's OK.
