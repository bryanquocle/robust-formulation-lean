# Project State

- **Current Phase:** Phase 4 Gate 3 remediation implemented (Claude, `059e21f`..`ca0b064` + closeout commit) -> Gemini closeout audit
- **Last Updated:** 2026-12-14
- **Branch:** `master` (local only, not pushed)

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** 28 jobs, exit 0, zero `sorry`, zero warnings, no `native_decide` / `ofReduceBool`
- **`lake env lean RobustFormulation/AxiomAudit.lean`:** exit 0; 107 theorems, standard axioms only (103 `[propext, Classical.choice, Quot.sound]`, 1 `[propext, Quot.sound]`, 2 `[propext]`, 1 none)
- **`lake env lean audits/phase-4/Phase4Attack.lean`:** exit 1 by design; fails only at lines 7, 8, 13 (P4-01)
- **Python:** 49/49 OK, 0 skips, on SciPy 1.7.1, 1.8.0, 1.17.1 (bare repo Python: 33 pass + 16 skip); `Witnesses.lean` and `Phase4Witnesses.lean` regenerate byte-identically
- **Frozen:** `git diff ad62966..HEAD` on all v1 Lean modules, `audits/phase-2`, `audits/phase-3` is empty; `data/`, `SPEC.md`, `audits/phase-4/` untouched by Claude

## Preserved Benchmarks (USD/kg RAW batch, nominal Y = 0.90)
- Nominal `25014841/8125000` ($3.078750); v1 box `75400032293/20200000000` ($3.732675)
- Coupled `2319860921/650000000` ($3.569017); coupled PoR `24513357/50000000` ($0.490267)
- Box over-conservatism removed `1719064309/10504000000` ($0.163658)

## Gate 3 Remediation Status
- **P4-01 (blocker):** DONE. Length guard in `evaluateCoupledWithFarkas`, `evaluateCoupledWithFarkas_length_mismatch`
- **P4-03 (blocker):** DONE. `checkFrozenCoupledBenchmark`, `evaluateFrozenCoupledBenchmark` (+ soundness); `checkDesignatedCoupledPoR`, `coupledA_designated_por_certified`
- **P4-02 / P4-06 / P4-07:** DONE. Rounding regressions + emitter warning; `coupledUpper` scope docstring + `salty`; 3-row `proteinRay`
- **P4-04 / P4-05:** Deferred to Phase 5 (not implemented)
- **Known frozen-v1 limitation:** `RobustLP.evaluateWithFarkas` keeps the P4-01 length quirk (untouched)

## Next 3 Actions
1. Gemini: closeout audit of `059e21f`, `04ae7ad`, `ca0b064` and the STATE/DECISIONS commit.
2. Bryan: decide on pushing to GitHub after closeout (nothing pushed).
3. Gemini: specify Phase 5 (P4-04 margins, P4-05 residual closure) if pursued.

## Active Blockers
- None.
