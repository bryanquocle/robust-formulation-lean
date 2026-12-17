# Repository State — `robust-formulation-lean`

- **Branch / Remote:** `main` (local only, unpushed ahead of `origin/main`)
- **Verified Production Commit:** `9ea9d164670f69f374ab9bc416ed9c52434ea430` (`9ea9d16`, Group E closeout)
- **Prior Released Baseline:** `v0.8.1` (`ac1ff24` + docs `52104de`, Zenodo concept `10.5281/zenodo.25260307`, `v0.8.1` DOI `10.5281/zenodo.25260308`)
- **Release Governance Status:** **`v0.9.0 — STEP 6A PREPARED, AWAITING STEP 6B INSPECTION`** (Steps `6C–6E` push/tag/GitHub Release/Zenodo **NOT** authorized)

## Audit Chain (`d420601` → `9ea9d16`)
- `d420601` (Phase 9 R01 prod) → `442d8b3` (ChatGPT whole-package audit) → `b2f010d` (Gemini adjudication) → `ba450fe`, `619029b`, `cf5c724`, `eac4389`, `8dec6a2`, `1d87cbd`, `9ea9d16` (`WR-01`–`WR-13` + `WR-G01`–`WR-G03` + Bryan Decisions 1–2).
- **ChatGPT Step 4 Verdict on `9ea9d16`:** **`CLOSE — READY FOR BRYAN v0.9.0 AUTHORIZATION`**. Step 5 authorization recorded in `7b06dae`.
- **Reconciled Notes (`DECISIONS.md`):** Note A `CLOSED — NONBLOCKING`; Note B (`84` = `14+8+6+12+10+17+17+0`; `1,246+84+19 = 1,349`); `WR-04` per-file atomic writes, no multi-file OS-crash rollback.

## Verified Metrics on `9ea9d16` (re-run at Step 6A)
- `lake build`: `68` jobs, `0` warnings, `0` `sorry`; `AllergenGraph.lean` has `0` imports.
- `scripts/ci_audit.py scan`: `33` Lean files, `0` banned constructs.
- `scripts/ci_audit.py axioms`: `3,792` compiled `thmInfo` constants, `1,349/1,349` explicit public theorems audited, `0` `axiom` declarations, standard axioms only.
- `scripts/ci_audit.py attacks`: `9/9` match `scripts/attack_manifest.json`.
- Python `unittest`: `291/291` (`197` + `79` + `15`, `0` skips).
- Benchmarks: `58` Phases 1–8.1 continuous + `7` Phase 9 discrete families (`B1–B7`), reported separately.
- Witnesses & Data: `8/8` byte-identical (`7/7` unchanged since `v0.8.1`; `Phase9Witnesses.lean` `7be800c5...`), `6` CSVs.

## Step 6A (local commit on `main`)
- Updated `CITATION.cff`, `.zenodo.json`, `lakefile.toml` (`0.9.0`), `README.md`, `REPRODUCIBILITY.md` (6 CSV + 8 witness LF SHA-256), new `CHANGELOG.md`, this file, and appended to `DECISIONS.md`.
- No Lean, Python, script, data, `SPEC.md`, `AGENTS.md`, `CLAUDE.md`, `LICENSE`, `lean-toolchain`, CI or `audits/` file changed.
- **Placeholders for 6B:** `date-released` / `publication_date` = `2026-12-16`, to align with the actual tag date at Step 6C/6E. No `v0.9.0` version DOI exists yet; it is back-filled at Step 6E.

## Next Gate
- **Step 6B:** Bryan (with Gemini/ChatGPT) inspects the Step 6A commit.
- **Then, only if authorized:** `6C` push + tag `v0.9.0`; `6D` GitHub Release + manual Zenodo New Version on concept `25260307`; `6E` version-DOI back-fill.
