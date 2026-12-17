# Reproducibility Manifest (`v0.9.0`)

This document records the exact software environment, verification commands, expected outputs, and cryptographic SHA-256 checksums required to independently reproduce `robust-formulation-lean` **`v0.9.0`** (verified production commit `9ea9d16`).

---

## 1. Software Environment

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (core `Init` / `Std` only, **zero Mathlib**; pinned in [`lean-toolchain`](lean-toolchain))
- **Python / Solver Environment (Verified):**
  - Reference Windows environment: Anaconda Python `3.9.7`, SciPy `1.7.1` (`highs` LP solver)
  - Earlier closeout audits also ran on Python `3.9.12` / SciPy `1.8.0` and Python `3.11.18` / SciPy `1.17.1`
  - **Bare stdlib mode (no SciPy):** `--validate-csv`, `python/allergen_verify.py`, `scripts/ci_audit.py` and the non-solver unit tests run without SciPy; the LP solver tests skip cleanly unless SciPy is installed. The `0`-skip counts below require SciPy.

---

## 2. Independent Verification Commands

### Linux / macOS (`bash`)

```bash
# 1. Build the Lean 4 library (expected: 68 jobs, 0 warnings, exit 0)
lake build

# 2. Axiom audit (expected: 1,349 theorem audit results, standard axioms only)
lake env lean RobustFormulation/AxiomAudit.lean

# 3. Banned-construct scan (expected: 33 Lean files, 0 banned constructs)
python scripts/ci_audit.py scan

# 4. Whole-environment audit (expected: 3,792 compiled theorems under RobustFormulation.*,
#    1,349/1,349 explicit theorems covered: 0 missing, 0 stale, 0 duplicates, 0 custom axioms)
python scripts/ci_audit.py axioms

# 5. Historical attack replays (expected: 9/9 match scripts/attack_manifest.json,
#    including Phase9Attack.lean and WholeRepoAttack.lean)
python scripts/ci_audit.py attacks

# 6. Python suites (expected: 197 + 79 + 15 = 291 tests OK, 0 skips with SciPy)
python -m unittest python/test_solve_and_emit.py
python -m unittest python/test_allergen_verify.py
python -m unittest python/test_ci_audit.py
```

### Windows (`PowerShell` with Anaconda Python `3.9.7`)

```powershell
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build
lake env lean RobustFormulation/AxiomAudit.lean

& "C:\Users\bryan\anaconda3\python.exe" scripts/ci_audit.py scan
& "C:\Users\bryan\anaconda3\python.exe" scripts/ci_audit.py axioms
& "C:\Users\bryan\anaconda3\python.exe" scripts/ci_audit.py attacks

& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_allergen_verify.py
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_ci_audit.py
```

The attack manifest pins each file's exit code and exact error lines: Phase 2 (`43, 44, 46`), Phase 4 (`7, 8, 13`), Phase 6 (`29, 36, 46, 58, 81, 114, 127`), Phase 9 (`18, 26, 33, 43, 48, 53, 58, 70, 107`) and `WholeRepoAttack.lean` (`13` for `WR-01`, `54` for `WR-09`) must fail at exactly those lines; Phases 5, 7, 8 and 8.1 must exit `0`.

### Witness Module Regeneration

```bash
# Phases 1–8.1 (7 modules)
python python/solve_and_emit.py --emit RobustFormulation/Witnesses.lean \
  --emit-phase4 RobustFormulation/Phase4Witnesses.lean \
  --emit-phase5 RobustFormulation/Phase5Witnesses.lean \
  --emit-phase6 RobustFormulation/Phase6Witnesses.lean \
  --emit-phase7 RobustFormulation/Phase7Witnesses.lean \
  --emit-phase8 RobustFormulation/Phase8Witnesses.lean \
  --emit-phase8-1 RobustFormulation/Phase8_1Witnesses.lean

# Phase 9 (1 module)
python python/allergen_verify.py --emit-phase9 RobustFormulation/Phase9Witnesses.lean
```

Expected: all `8` files byte-identical to the checksums below. The multi-output CLI validates all inputs and renders every file before writing, rejects duplicate targets, and replaces each file atomically; it does not roll back several files together after an OS crash mid-write.

---

## 3. Cryptographic SHA-256 Checksums (`v0.9.0`)

Digests are of the **LF** Git blobs (`git show 9ea9d16:<path> | sha256sum`). On a Windows checkout with `core.autocrlf=true` the working-tree files have CRLF line endings and hash differently; compare against `git show HEAD:<path>` or a file with LF line endings.

### Frozen Benchmark Input Datasets (`data/`, 6 files)

| File | SHA-256 |
| :--- | :--- |
| `data/sausage_ingredients.csv` | `34bcaa174b3a4df28cac735b16c0207e0e113cc94fbbd2a1ca387a5490cc883e` |
| `data/sausage_ingredients_p5.csv` | `c67e39ff67ce722dd0379ed3e3cbf9f99fbde4727ca25eb73376f7561b120ff0` |
| `data/dairy_streams.csv` | `0fee994c573f86c7caaa1bb9aa9beb12788fe5985223455a9bee712a01b7dce6` |
| `data/cpg_bar_ingredients.csv` | `abc5923a0a12e5ce64abb27762136c6fb3de0ba49108851be077e9c56281907f` |
| `data/biosecurity_ration_stocks.csv` | `5ffa454e0b754f21aab8898ea9723c66b5d40857f36da2732c665fabfd04e42f` |
| `data/allergen_skus.csv` | `c249536d553da34ecec2f52407c918bb037c6f628266803bda8c6198d02a6ed4` |

### Deterministically Generated Lean Witness Modules (`RobustFormulation/`, 8 files)

| Module | CLI Flag | SHA-256 | vs `v0.8.1` |
| :--- | :--- | :--- | :--- |
| `RobustFormulation/Witnesses.lean` | `--emit` | `5d565cfbfd1bf0db89f2be8e985e0fbba7c84d05876a8e55918f3c4485d8413b` | Unchanged |
| `RobustFormulation/Phase4Witnesses.lean` | `--emit-phase4` | `141f3fbba9107b96ce146537eb001c206b418cb009e9e90bef892199604de444` | Unchanged |
| `RobustFormulation/Phase5Witnesses.lean` | `--emit-phase5` | `edbce171fffbb13f1483ea79a360fbc04972e984bd605bb26ded908e8a1b1328` | Unchanged |
| `RobustFormulation/Phase6Witnesses.lean` | `--emit-phase6` | `e2ab8d821a04508be9ba450fbd27cff938744900148c5d7f9821f36131f1c6a5` | Unchanged |
| `RobustFormulation/Phase7Witnesses.lean` | `--emit-phase7` | `d24db0499249bcab396bd5e27975ab8329d50be5280c46b8c001ca84cc12b39c` | Unchanged |
| `RobustFormulation/Phase8Witnesses.lean` | `--emit-phase8` | `10e2d844f9ccabd2d038489053ded5f865bf06a47ef6a14f2fa8c1a15a149a44` | Unchanged |
| `RobustFormulation/Phase8_1Witnesses.lean` | `--emit-phase8-1` | `59b6c282f73cff12433e2347933bda0364b4d9f380fa5390389dc9e4a338dfc9` | Unchanged |
| `RobustFormulation/Phase9Witnesses.lean` | `--emit-phase9` (`allergen_verify.py`) | `7be800c5e270c40a6a13bf80cbb51544f533373e43f26658485dd99e27422cf6` | New since `v0.8.1`; last changed by the `WR-12` docstring |
