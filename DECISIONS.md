# Architectural Decisions Log

- **[2026-12-14 | Gemini]** Placed the live Lean 4 repository outside OneDrive at `C:\Users\bryan\dev\robust-formulation-lean` to prevent `.lake/` binary sync churn and Windows file-lock errors.
- **[2026-12-14 | Gemini]** Pinned `leanprover/lean4:v4.36.0` with zero Mathlib dependency to match the locally installed toolchain and keep kernel builds fast.
- **[2026-12-14 | Gemini]** Scoped the pilot to USDA FSIS cooked sausage (`9 CFR 319.180`) box-robust formulation + Weak Duality + Farkas infeasibility certificates, deferring coupled physical simplex uncertainty ($f_j + w_j + p_j + \text{ash}_j = 1$) to Phase 4 and rejecting premature platform/dashboard bloat (`TerraOS-Verify`).
- **[2026-12-14 | Gemini]** Adopted a four-valued `Verdict` (`verified`, `infeasible`, `indeterminate`, `invalid`) so insufficient evidence or overlapping uncertainty intervals are never conflated with physical batch failure.
