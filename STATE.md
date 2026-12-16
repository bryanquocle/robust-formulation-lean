# State

- **Phase**: **Phase 9 (`Option 9B — AllergenGraph`) Gate 3 remediation implemented on local `main` (unpushed); awaiting Gemini closeout review**
- **Baseline / Remote**: `origin` = `https://github.com/bryanquocle/robust-formulation-lean` (public, Apache-2.0); `v0.8.1` (`ac1ff24`, Zenodo `10.5281/zenodo.25260307` / `25260308`); Phase 9 freeze `40a4b7b`; impl `6ec640a`; ChatGPT audit `26ab178`; adjudication `438ef22`
- **Toolchain**: `leanprover/lean4:v4.36.0` (core only, zero Mathlib); Python `C:\Users\bryan\anaconda3\python.exe` (Python `3.9.7`, SciPy `1.7.1`; `allergen_verify.py` stdlib-only)
- **Gate 3 remediation (Waves 1–6, all 15 findings)**: Python `SKU`/`Run` `__post_init__` + boundary re-checks, `_validate_cleaning`, iterables materialized once, Tier 3 pinned to `FROZEN_ALLERGEN_SKUS` (`P9-02/08/12`); Nodup parents, same-line causal rework, single-line + antichain guards, `multiline_antichain_wash_lower_bound` (`P9-01/03/G02/G03`); `LabelConsistent` + label/PAL-independent `checkCrossContactSafe`, non-major exact-token screen, isolated B4 control (`P9-04/09/10`); whole-record `runStateBefore`, strict check requires valid inputs, `checkLineBAllergenFree` in Tier 2/3, `finalLineState` + `line_concat_iff_continue`, `LineState.possibleCrossContactResidue`, `checkCoversCatalog` (`P9-05/06/11/G01`); SPEC §13.3 B2/B7 + §13.4 six levels and TCB (`P9-07/10`).
- **Verified (Gate 3 commit)**: `lake build` 68 jobs, 0 warnings; AxiomAudit `1236` theorems, standard axioms only; Python `56/56` + `172/172`, 0 skips; `8/8` witnesses byte-identical (Phase9Witnesses `77f8b944`); `AllergenGraph.lean` 0 imports; frozen Phase 1–8.1 diff empty.
- **Attack replays**: P5/P7/P8/P8.1 exit 0; P6 exit 1 (7 expected errors); `Phase9Attack.lean` exit 1 on `p9_01/03/04/05/06` plus two Line_B-policy side effects (`P9-02` line 26, `P9-11` line 107); `p9_07/09/10/12` and the P9-06 controls still compile.
- **Policy choices made per the remediation doc (Bryan may still overrule)**: SPEC §13.3 B2/B7 wording, `Line_B` major-allergen-free rule, `possibleCrossContactResidue` carry-over rule.
- **Release & CI Guardrails**: Keep CI `--` comment-skipping grep; CI count now `1236`. Bump `.zenodo.json`/`CITATION.cff` only when cutting `v0.9.0`. No push, tag or Zenodo without Bryan.
- **Next 3 Actions**:
  1. Gemini: Gate 3 closeout review of the remediation commit.
  2. Bryan: confirm or overrule the three policy choices above.
  3. After sign-off: cut `v0.9.0` (README, CITATION, `.zenodo.json`, tag, Zenodo).
