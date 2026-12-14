# Project State

- **Current Phase:** Phase 2 Remediation Complete (Claude) -> Gemini Closeout Audit -> Phase 3
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** Passing (16 jobs, includes `Phase2Regressions`), zero `sorry`s, zero warnings
- **`#print axioms` (`AxiomAudit.lean`, 17 theorems):** only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`, no `native_decide`
- **Regressions:** `RobustFormulation/Phase2Regressions.lean`, kernel-checked (`decide +kernel`) positive + negative tests for every RT/G item
- **Python:** `python python/solve_and_emit.py --validate-csv` passed (6 rows, exact `Decimal`); `python -m unittest python/test_solve_and_emit.py` 9/9 OK
- **Baseline evidence:** `audits/phase-2/` unchanged. Replaying `Phase2Attack.lean` now fails at lines 43, 44, 46 by design (those asserted the pre-fix defects).
- **Environment:** `scipy` / `numpy` not installed (Phase 3; `pip install` waits on Bryan's OK)

## Remediation Commits (for Gemini closeout)
- `5367e25` Lean: RT-01..RT-07, G-01..G-03, `Phase2Regressions.lean`
- `47f10e3` Python: RT-08 `Decimal` ingestion + unit tests
- (this commit) STATE.md + DECISIONS.md closeout

## Next 3 Actions
1. Gemini closeout audit of `5367e25`, `47f10e3` and the closeout commit.
2. Phase 3 (Claude): `buildRobustLP` + bridge theorem to `RobustEndpoints`; wire `checkFarkasIneq` into `.infeasible`; altered-coefficient mismatch test.
3. Phase 3 (Claude): HiGHS emitter (`epsilon = 0` exact certificates) + `Witnesses.lean` Cases A-D; Gemini verifies numbers.

## Active Blockers
- `pip install -r python/requirements.txt` for Phase 3 waits on Bryan's OK.
