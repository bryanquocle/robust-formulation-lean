# State

- **Phase**: **Phase 9 (`Option 9B — AllergenGraph`) OPEN pending `P9-GATE3-R01` & wording follow-up (base `74cfe1a`, local `main`, unpushed)**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `v0.8.1` (`ac1ff24`, Zenodo `10.5281/zenodo.25260307` / `25260308`); Phase 9 freeze `40a4b7b`; impl `6ec640a`; audit `26ab178`; adj `438ef22`; rem `74cfe1a`
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (Python `3.9.7`, SciPy `1.7.1`; `allergen_verify.py` stdlib-only)
- **User Policy Sign-offs (2026-12-16)**:
  - `P9-07` **APPROVED WITH MODIFICATION**: keep B7 reconciliation; remove `21 U.S.C. § 343(a)/(w)` B2 attribution per FDA Ed. 5 D.11; replace `"legally permissible sanitation"` with `"satisfies the modeled sanitation and cross-contact constraints"`.
  - `P9-05` **APPROVED**: enforce `Line_B` allergen-free policy in Tiers 2–3; distinguish schedule dedication from validated physical segregation.
  - `P9-06` **APPROVED WITH MODIFICATION**: keep `possibleCrossContactResidue`; remediate `P9-GATE3-R01` below.
- **`P9-GATE3-R01` Adjudicated (Blocking, `audits/phase-9/Phase9-Gate3-R01-Adjudication-and-Handoff.md`)**: Reproduced in Python + Lean (`decide +kernel` + universal proof) across Cases A/B/C where supplier/equipment `sesame` overlaps direct `sesame`, deadlocking `pal`. Minimal Option 1 adopted: restrict PAL rule to `unresolvedPossibleExposure = (effectiveSupplierCC ++ possibleCrossContactResidue) \ effectiveDirect`; defer Option 2 hazard-assessment gating to Phase 11 `EvidenceCore`.
- **Verified (`74cfe1a`)**: `lake build` 68 jobs, 0 warnings; AxiomAudit `1236` theorems, standard axioms only; Python `56/56` + `172/172`, 0 skips; `8/8` witnesses byte-identical; `Phase9Attack.lean` lines `26, 107` accepted as `Line_B` policy consequences.
- **Release & CI Guardrails**: Keep CI `--` comment-skipping grep; update CI count for new `Phase9Gate3` theorems. Bump `.zenodo.json`/`CITATION.cff` only when cutting `v0.9.0`. No push, tag or Zenodo without Bryan.
- **Next 3 Actions**:
  1. Claude Code: execute Tasks R1–R3 per `audits/phase-9/Phase9-Gate3-R01-Adjudication-and-Handoff.md`.
  2. Gemini: final Phase 9 Gate 3 closeout audit after follow-up commit.
  3. Bryan: authorize `v0.9.0` push / GitHub release / Zenodo deposit.
- **Active Blockers**: 1 (`P9-GATE3-R01` + `P9-07`/`P9-05` wording polish).
