# Project State

- **Current Phase:** Phase 4 Spec Frozen (Gemini) -> Claude Implementation (`CoupledSimplex`)
- **Last Updated:** 2026-12-14

## Build & Verification Status
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4, zero Mathlib)
- **`lake build` (v1 frozen at `ad62966`):** Passing (22 jobs), zero `sorry`s, standard axioms only (42 theorems)
- **Python (`test_solve_and_emit.py`):** 33/33 OK + byte-identical `Witnesses.lean` on SciPy 1.7.1, 1.8.0, and 1.17.1

## v1 Frozen Results (USD per kg RAW batch)
- **Nominal (`Y = 0.90`):** `$3.078750/kg` (`25014841/8125000`)
- **Independent-Box Robust:** `$3.732675/kg` (`75400032293/20200000000`), PoR `+21.24%` (`$0.653925/kg`)
- **Phase 4 Target (Coupled `f+w+p+s ≤ 1`, pre-checked):** `$3.569017/kg` (`2319860921/650000000`), PoR `+15.92%` (`$0.490267/kg`), saving `$0.163658/kg` (`25.03%` of box premium)

## Next 3 Actions (Claude — Phase 4)
1. Implement additive `RobustFormulation/CoupledSimplex.lean` (`eval_le_coupledUpper`, `coupledRobust`, `buildCoupledRobustLP`, bridges, `checkCoupledPriceOfRobustness`) per `SPEC.md` §7 and `audits/phase-4/Phase4-Spec-and-Handoff.md`.
2. Add `--emit-phase4` to `python/solve_and_emit.py` (keeping v1 `Witnesses.lean` byte-identical), emit `RobustFormulation/Phase4Witnesses.lean`, and add `RobustFormulation/Phase4Regressions.lean` + Python tests + `AxiomAudit.lean` entries.
3. Run `lake build` and `unittest`, update `STATE.md` (`< 60` lines) and `DECISIONS.md`, commit cleanly, and return commit IDs to Gemini.

## Active Blockers
- None.
