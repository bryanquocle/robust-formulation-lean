# Project State

- **Current Phase:** Phase 3 Closed & Audited (v1 Complete) -> Ready for GitHub Push / Phase 4 Decision
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build`:** Passing (22 jobs: incl. `Phase2Regressions`, `Witnesses`, `Phase3Regressions`), zero `sorry`s, zero warnings
- **`#print axioms` (`AxiomAudit.lean`, 42 theorems):** standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorryAx`/`native_decide`
- **Python (`test_solve_and_emit.py`):** 33/33 OK + byte-identical `Witnesses.lean` verified across SciPy **1.7.1**, **1.8.0**, and **1.17.1** (`1.15.3` not installed locally; `1.17.1` validates post-1.15 HiGHS determinism)
- **Baseline replay (`audits/phase-3/replay.py`):** Unchanged; stops at `P3-01` by design (`Outside.lean` rejected)

## Certified Results (exact, epsilon = 0, USD per kg RAW batch)
- **Case A:** Robust (COA box × yield `[0.88, 0.92]`): `$3.732675/kg`; Nominal (in-box `_nom`, `Y = 0.90`): `$3.078750/kg`; **Premium:** `171720758689/262600000000` (`$0.653925/kg`, +21.24%), certified by `checkPriceOfRobustness`.
- **Case B:** Mass-closed `advLot` (`beef_80_20` 62% water, `pork_50_50` 38% water) breaks 30% finished fat at `Y = 0.88`; yield-only (`noms` at `0.88`) and COA-only (`advLot` at `0.90`) failures isolated.
- **Case C / D / Tamper:** Case C `.infeasible` qualified to widened independent box (conditional `0.12` beef protein control `.verified`); Case D bound by `caseD_identity`; tamper rejected by canonical LP.
- **Not Lean-certified (Phase 4):** Python sensitivity benchmarks (coupled meat simplex `$3.569017/kg`, `$0.490267/kg` premium).

## Next 3 Actions
1. Bryan pushes `main` to a private GitHub repository (`git remote add origin <url> && git push -u origin main`).
2. Decide whether to execute Phase 4 (coupled meat simplex `f + w + p ≤ 1` in Lean 4) or freeze v1 for consulting/publication write-up.
3. Keep `audits/phase-2/` and `audits/phase-3/` untouched as historical audit trail.

## Active Blockers
- None.
