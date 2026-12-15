# State

- **Phase**: Phase 4 Gate 3 Dispositions Recorded (Gemini) — Cleared for Claude Remediation
- **Branch / Base**: `main` at `f97ce08` (implementation `01a5ee8`) + Gate 3 review commit
- **Toolchain**: Lean `v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (conda-activated SciPy for LP emission)
- **Latest Verification (Baseline before remediation)**:
  - `lake build`: 28 jobs, 0 errors, 0 `sorry`, 0 warnings, standard axioms only (74 theorems audited).
  - `lake env lean audits/phase-4/Phase4Attack.lean`: exit 0 (baseline bypasses `P4-01`..`P4-07` reproduced).
  - `python -m unittest python/test_solve_and_emit.py`: 42/42 OK (33 passed, 9 skipped without SciPy on bare PATH).
- **Dispositions (`P4-01`..`P4-07`)**:
  - **Blockers (Mandatory)**: `P4-01` (`evaluateCoupledWithFarkas` length guard), `P4-03` (frozen benchmark wrappers + `checkDesignatedCoupledPoR`).
  - **Non-Blocking Improvements**: `P4-02` (rounding rejections), `P4-06` (`coupledUpper` scope docstring + `salty` regression), `P4-07` (`proteinRay` 3-row regression).
  - **Deferred to Phase 5**: `P4-04` (operational safety margins), `P4-05` (ash/carb residual closure).
  - **Known Frozen v1 Note**: `RobustLP.lean:336–343` (`evaluateWithFarkas`) shares `P4-01` quirk; preserved untouched under v1 freeze.
- **Preserved Exact Benchmarks (USD/kg raw)**:
  - Nominal optimum: `25014841/8125000` (`$3.078750`)
  - Box optimum (v1): `75400032293/20200000000` (`$3.732675`)
  - Coupled optimum: `2319860921/650000000` (`$3.569017`)
  - Coupled PoR (`ε = 0`): `24513357/50000000` (`$0.490267`)
  - Over-conservatism removed: `1719064309/10504000000` (`$0.163658`)
- **Next 3 Actionable Tasks for Claude (per `audits/phase-4/Phase4-Remediation-Handoff.md`)**:
  1. Fix `evaluateCoupledWithFarkas` (`P4-01`) + add `checkFrozenCoupledBenchmark`/`evaluateFrozenCoupledBenchmark` (`P4-03`) and `LinCoeff.coupledUpper` docstring (`P4-06`) in `CoupledSimplex.lean`.
  2. Emit `checkDesignatedCoupledPoR` / `coupledA_designated_por_certified` in `solve_and_emit.py` / `Phase4Witnesses.lean` and add Python verification tests in `test_solve_and_emit.py`.
  3. Add `P4-01`/`P4-02`/`P4-03`/`P4-06`/`P4-07` permanent regressions to `Phase4Regressions.lean`, audit axioms in `AxiomAudit.lean`, verify `Phase4Attack.lean` fails on `P4-01` lines 7/8/13, and confirm frozen v1/v2/v3 byte integrity.
