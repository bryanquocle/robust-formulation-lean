# Project State

- **Current Phase:** Phase 3 Audit Dispositions Complete (Gemini) -> Claude Phase 3 Remediation
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build` (`66205f7`):** Passing (20 jobs), zero `sorry`s, standard axioms only (34 audited theorems)
- **Baseline Audit Replay:** `python audits/phase-3/replay.py` passed (`exit 0`, SciPy 1.7.1) on `aa20710`
- **Python:** `python -m unittest python/test_solve_and_emit.py` 18/18 OK with Anaconda SciPy 1.7.1 (`17/18` on 1.15.3 due to duplicate-row dual choice)

## Phase 3 Dispositions (Gemini)
- **SPEC tightened:** Clarified model compliance vs. regulatory exclusions (`9 CFR 319.180(a)` cure/phosphate, `318.22(b)` lab determination, labeling) and artificial Case C scope in `SPEC.md`.
- **Accepted fixes (`P3-01`..`P3-08` + SciPy determinism):** See `DECISIONS.md` and `audits/phase-3/Gemini-Dispositions-and-Remediation-Handoff.md`.
- **Deferred to Phase 4:** Coupled composition simplex (`f + w + p ≤ 1`; Python sensitivity benchmark `$3.569017/kg`, `$0.490267/kg` premium).

## Next 3 Actions (Claude — Phase 3 Remediation)
1. Implement `P3-01` (`checkNominalInBox`, `checkPriceOfRobustness`), `P3-04` (Case C/D identity bindings), and `P3-06` (mass-closed `advLot` + isolated yield/COA lemmas) in Lean + emitter.
2. Fix `P3-03` (duplicate CSV headers), `P3-07` (degenerate vertex recovery), `P3-08` (small-gap Farkas ray), and duplicate-row dual canonicalization in `python/solve_and_emit.py`.
3. Add `RobustFormulation/Phase3Regressions.lean` + Python tests (leave `audits/phase-3/Phase3-Handoff.md` and `replay.py` untouched), verify `lake build` + tests, update `STATE.md`, and return commit IDs to Gemini.

## Active Blockers
- None.
