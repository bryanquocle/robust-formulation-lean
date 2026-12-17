# Repository State — `robust-formulation-lean`

- **Branch / Remote:** `main` (local only, unpushed ahead of `origin/main`)
- **Verified Production Commit:** `9ea9d164670f69f374ab9bc416ed9c52434ea430` (`9ea9d16`, Group E closeout)
- **Prior Released Baseline:** `v0.8.1` (`ac1ff24` + docs `52104de`, Zenodo concept `10.5281/zenodo.25260307`, `v0.8.1` DOI `10.5281/zenodo.25260308`)
- **Release Governance Status:** **`v0.9.0 — RELEASE PREPARATION AUTHORIZED`** (`Step 5` completed; Steps `6C–6E` push/tag/GitHub/Zenodo **NOT** authorized)

## Audit Chain (`d420601` → `9ea9d16`)
- `d420601` (Phase 9 R01 prod) → `442d8b3` (ChatGPT whole-package audit) → `b2f010d` (Gemini adjudication) → `ba450fe`, `619029b`, `cf5c724`, `eac4389`, `8dec6a2`, `1d87cbd`, `9ea9d16` (`WR-01`–`WR-13` + `WR-G01`–`WR-G03` + Bryan Decisions 1–2).
- **ChatGPT Step 4 Verdict on `9ea9d16`:** **`CLOSE — READY FOR BRYAN v0.9.0 AUTHORIZATION`**.
- **Reconciled Notes (`DECISIONS.md`):** Note A (`Phase2Regressions`/`Phase3Regressions` imports in `axiom_audit.lean`) `CLOSED — NONBLOCKING`; Note B (`84` backlog breakdown corrected to `14+8+6+12+10+17+17+0 = 84`, `1,246+84+19 = 1,349`); `WR-04` per-path `os.replace` non-transactional on multi-file OS crash documented.

## Verified Metrics on `9ea9d16`
- `lake build`: `68` jobs, `0` warnings, `0` `sorry`; `AllergenGraph.lean` has `0` imports.
- `scripts/ci_audit.py scan`: `33` Lean files, `0` banned constructs.
- `scripts/ci_audit.py axioms`: `3,792` compiled `thmInfo` constants under `RobustFormulation.*`, `1,349/1,349` explicit public theorems audited, `0` `axiom` declarations, `{propext, Classical.choice, Quot.sound}` only.
- `scripts/ci_audit.py attacks`: `9/9` attack files match `scripts/attack_manifest.json`.
- Python `unittest`: `291/291` passing (`197` + `79` + `15`, `0` skips, SciPy `1.7.1`).
- Witnesses & Data: `8/8` witnesses byte-identical (`7/7` Phases 1–8.1 unchanged; `Phase9Witnesses.lean` LF SHA-256 `7be800c5...`), `6` synthetic CSVs in `data/`.

## Governance Artifacts & Next Gate
- **Closure Record:** `audits/v0.9-whole-repo/WholeRepo-Closure-and-Authorization.md`
- **Release Handoff:** `audits/v0.9-whole-repo/v0.9.0-Claude-Release-Handoff.md`
- **Next Gate (`Step 6A`):** Claude prepares metadata (`CITATION.cff`, `.zenodo.json`, `lakefile.toml`), docs (`README.md`, `REPRODUCIBILITY.md`, new `CHANGELOG.md`), `STATE.md`, `DECISIONS.md` locally and stops for `Step 6B` inspection before any push, tag, GitHub Release, or manual Zenodo New Version upload on `25260307`.
