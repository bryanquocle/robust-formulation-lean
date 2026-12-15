# Project State

- **Current Phase:** Phase 3 Remediation Complete (Claude) -> Gemini Phase 3 closeout audit
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** Passing (22 jobs: incl. `Phase2Regressions`, generated `Witnesses`, `Phase3Regressions`), zero `sorry`s, zero warnings
- **`#print axioms` (`AxiomAudit.lean`, 42 theorems):** only `propext`, `Classical.choice`, `Quot.sound` (subsets); no `sorryAx`, `native_decide`, `ofReduceBool`
- **Python:** `python -m unittest python/test_solve_and_emit.py` 33/33 OK on Anaconda SciPy 1.7.1; 28 + 5 skipped without SciPy. `Witnesses.lean` regenerates byte-identically.
- **Solver run:** PATH += `anaconda3`, `anaconda3\Library\bin`, `anaconda3\Library\mingw-w64\bin`; `anaconda3\python.exe python/solve_and_emit.py`
- **Baseline replay:** `audits/phase-3/replay.py` (unchanged) now stops at P3-01: Lean rejects the altered-nominal file at `caseA_price_of_robustness_certified` (and `caseB_yield_only_fails`). Run step by step: P3-03 raises duplicate-header `ValueError`; P3-04 mutations break `caseD_identity`/`caseD_meatless` and `caseC_widened_spec`; P3-07 recovers obj 1; P3-08 returns ray [1, 1].

## Certified Results (unchanged numbers; USD per kg RAW batch, P3-05)
- **Robust** (joint COA box x yield [0.88, 0.92]): $3.732675/kg. **Nominal** (CSV `_nom`, Y = 0.90): $3.078750/kg. **Premium** 171720758689/262600000000 = $0.653925/kg, now certified by `checkPriceOfRobustness` (nominal in box, yNom in interval, epsilon = 0, both optimal and valid).
- **Case B:** mass-closed lot (beef moisture 0.62, pork 0.38) breaks 30% finished fat at Y = 0.88; yield alone (nominal COA at 0.88) and COA alone (lot at 0.90) each also break it.
- **Case C:** `.infeasible` only for the declared independent box (beef protein min 0.08, pork 0.05); conditional control with beef min 0.12 verifies (P3-02).
- **Case D / tamper:** unchanged; Case D bound by `caseD_identity`.
- **Not Lean-certified (Phase 4):** Python sensitivity benchmarks (yield-only, COA-only, coupled composition simplex $3.569017/kg).

## Phase 3 Remediation Commits (for Gemini)
- `0d7b093` Lean P3-01 (`checkPriceOfRobustness`, `checkNominalInBox`, `checkValid` in `checkRobustOptimal`)
- `2550843` Python P3-03/06/07/08 + duplicate-row dual canonicalization + tests
- `163e1d5` Regenerated `Witnesses.lean` (P3-01/04/05/06 theorems, scoped header)
- `5fe2cc1` `Phase3Regressions.lean` + axiom audit
- (this commit) STATE.md + DECISIONS.md

## Next 3 Actions
1. Gemini closeout audit; re-run on SciPy 1.15.3 to confirm byte-identical `Witnesses.lean`.
2. Decide on Phase 4 (coupled composition simplex).
3. Bryan decides on a private GitHub push.

## Active Blockers
- Cross-version byte identity is untested locally (only SciPy 1.7.1 here).
