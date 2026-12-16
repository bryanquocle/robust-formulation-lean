# State

- **Phase**: **Phase 9 (`Option 9B — AllergenGraph`) Gate 3 R01 follow-up implemented on local `main` (unpushed); awaiting final Gemini closeout**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `v0.8.1` (`ac1ff24`, Zenodo `10.5281/zenodo.25260307` / `25260308`); Phase 9 chain: freeze `40a4b7b` → impl `6ec640a` → audit `26ab178` → adjudication `438ef22` → remediation `74cfe1a` → R01 sign-off `d985d87` → R01 fix (this commit)
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (Python `3.9.7`, SciPy `1.7.1`; `allergen_verify.py` stdlib-only)
- **Bryan's policy sign-offs (Dec 16, 2026)**: P9-07 approved with wording changes; P9-05 `Line_B` rule approved (internal policy, Tier 2/3 only); P9-06 approved with the R01 fix.
- **R01 fix**: `unresolvedSupplierCC` / `unresolvedPossibleExposure` (possible exposure minus effective direct) now scope the "may contain" requirements in `LabelConsistent` and `RunCompliant` (flat 7 conjuncts kept). Non-deadlock: `runCompliant_pal_witness`, `runCompliant_satisfiable`, `labelConsistent_satisfiable`, `checkRunCompliant_pal_witness` (canonical `palWitness`). `CrossContactSafe`, free-from, unknown, residue rules and `pal_does_not_excuse_cross_contact` unchanged.
- **R2 wording**: B2 now cites 117.135(c)(2)(i)/(c)(3) only (no 343(a)/(w) attribution); B7 says "satisfies the modeled sanitation and cross-contact constraints"; `Line_B` = modeled schedule dedication, not validated physical segregation; three senses of PAL kept apart (voluntary FDA PAL, internal policy, hazard assessment / preventive controls; PAL alone is not proof of physical risk control).
- **Verified**: `lake build` 68 jobs, 0 warnings; AxiomAudit `1246`, standard axioms only; Python `62/62` + `172/172`, 0 skips; `8/8` witnesses byte-identical (Phase9Witnesses `b0353c85`); oracle 4 + 100 catalogs; 0 imports; frozen diff empty.
- **Attack replays**: P5/P7/P8/P8.1 exit 0; P6 exit 1 (7 expected); `Phase9Attack.lean` exit 1 at lines 18, 26, 33, 43, 48, 53, 58, 70, 107 (as expected).
- **Release & CI Guardrails**: Keep CI `--` comment-skipping grep; CI count now `1246`. Bump `.zenodo.json`/`CITATION.cff` only when cutting `v0.9.0`. No push, tag or Zenodo without Bryan.
- **Next 3 Actions**:
  1. Gemini: final Gate 3 closeout audit of the R01 commit.
  2. On PASS: close Phase 9.
  3. Bryan: decide on `v0.9.0` release (README, CITATION, `.zenodo.json`, tag, Zenodo).
