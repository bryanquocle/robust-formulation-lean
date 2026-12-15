# State

- **Phase**: Phase 4 Closed (`1a49667`); Phase 5 Spec Frozen — Ready for Claude Code
- **Branch / Base**: `main` (local, unpushed)
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (SciPy `1.7.1`)
- **Latest Verification (`1a49667`)**:
  - `lake build`: 28 jobs, exit 0, 0 `sorry`, 0 warnings, standard axioms only (`107` theorems in `AxiomAudit.lean`)
  - `Phase4Attack.lean`: exits 1 on `P4-01` lines `7/8/13` by design; `test_solve_and_emit.py`: 49/49 OK (0 skips)
  - Frozen v1, `audits/phase-2/`, `audits/phase-3/`, `audits/phase-4/` diff clean
- **Verified Cost Waterfall (USD/kg raw, `ε = 0`)**:
  - Nominal `Y = 0.90`: `25014841/8125000` (`$3.078750`)
  - v1 Independent Box: `75400032293/20200000000` (`$3.732675`)
  - Phase 4 Coupled: `2319860921/650000000` (`$3.569017`); PoR `24513357/50000000` (`$0.490267`)
  - Phase 5a Two-Sided Slab (target): `230823137157/64675000000` (`$3.568970`)
  - Phase 5b-1 Scale-Robust `0.1 kg` Batch (target): `359947/100000` (`$3.599470`)
  - Phase 5b-2 Guardbanded + Scale `0.1 kg` Batch (target): `372977/100000` (`$3.729770`)
- **Next 3 Actions for Claude (per `audits/phase-5/Phase5-Spec-and-Handoff.md`)**:
  1. Implement `SlabCore.lean` (category-agnostic `BoxSlab`, universal `slabUpper`, `MassBox` ratio-clearing) + `ResidualSlab.lean` + `OperationalMargins.lean`.
  2. Add `--emit-phase5` to `solve_and_emit.py`, emit `Phase5Witnesses.lean` from `data/sausage_ingredients_p5.csv`, and add Phase 5 unit/determinism tests in `test_solve_and_emit.py`.
  3. Add `Phase5Regressions.lean`, register all new theorems in `AxiomAudit.lean` & `RobustFormulation.lean`, verify `lake build` + 0-skip tests, and submit for Gemini audit.
- **Active Blockers**: None.
