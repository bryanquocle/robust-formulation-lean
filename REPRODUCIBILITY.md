# Reproducibility Manifest (`v0.8.1`)

This document records the exact software environment, verification commands, expected outputs, and cryptographic SHA-256 checksums required to independently reproduce `robust-formulation-lean` **`v0.8.1`**.

---

## 1. Software Environment

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (core `Init` / `Std` only, **zero Mathlib**; pinned in [`lean-toolchain`](lean-toolchain))
- **Python / Solver Environment (Verified):**
  - Reference Windows environment: Anaconda Python `3.9.7`, SciPy `1.7.1` (`highs` LP solver)
  - Also verified in closeout audits on: Python `3.9.12` / SciPy `1.8.0` and Python `3.11.18` / SciPy `1.17.1`
  - **Bare stdlib mode (no SciPy):** `--validate-csv` and non-solver unit tests run without SciPy; all `34+` LP solver tests skip cleanly unless SciPy is installed.

---

## 2. Independent Verification Commands

### Linux / macOS (`bash`)

```bash
# 1. Build Lean 4 library (expected: 62 jobs, 0 warnings, exit 0)
lake build

# 2. Axiom audit (expected: 1,059 theorem declarations, standard axioms only)
lake env lean RobustFormulation/AxiomAudit.lean

# 3. Historical Gate 3 attack replays (expected exit codes: 0, 1 [7 errors], 0, 0, 0)
lake env lean audits/phase-5/Phase5Attack.lean
! lake env lean audits/phase-6/Phase6Attack.lean   # must fail with 7 errors (remediated P6 invariants)
lake env lean audits/phase-7/Phase7Attack.lean
lake env lean audits/phase-8/Phase8Attack.lean
lake env lean audits/phase-8-1/Phase8_1Attack.lean

# 4. Python preflight, solver parity, and 7-file byte-identity test suite (expected: 172 tests OK, 0 skips)
python -m unittest python/test_solve_and_emit.py
```

### Windows (`PowerShell` with Anaconda Python `3.9.7`)

```powershell
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build
lake env lean RobustFormulation/AxiomAudit.lean

lake env lean audits/phase-5/Phase5Attack.lean      # exit 0
lake env lean audits/phase-6/Phase6Attack.lean      # exit 1 (7 expected errors at lines 29,36,46,58,81,114,127)
lake env lean audits/phase-7/Phase7Attack.lean      # exit 0
lake env lean audits/phase-8/Phase8Attack.lean      # exit 0
lake env lean audits/phase-8-1/Phase8_1Attack.lean  # exit 0

& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py
```

### Witness Module Regeneration

```bash
python python/solve_and_emit.py --emit RobustFormulation/Witnesses.lean \
  --emit-phase4 RobustFormulation/Phase4Witnesses.lean \
  --emit-phase5 RobustFormulation/Phase5Witnesses.lean \
  --emit-phase6 RobustFormulation/Phase6Witnesses.lean \
  --emit-phase7 RobustFormulation/Phase7Witnesses.lean \
  --emit-phase8 RobustFormulation/Phase8Witnesses.lean \
  --emit-phase8-1 RobustFormulation/Phase8_1Witnesses.lean
```

---

## 3. Cryptographic SHA-256 Checksums (`v0.8.1`)

### Frozen Benchmark Input Datasets (`data/`)

| File | SHA-256 |
| :--- | :--- |
| `data/sausage_ingredients.csv` | `34bcaa174b3a4df28cac735b16c0207e0e113cc94fbbd2a1ca387a5490cc883e` |
| `data/sausage_ingredients_p5.csv` | `c67e39ff67ce722dd0379ed3e3cbf9f99fbde4727ca25eb73376f7561b120ff0` |
| `data/dairy_streams.csv` | `0fee994c573f86c7caaa1bb9aa9beb12788fe5985223455a9bee712a01b7dce6` |
| `data/cpg_bar_ingredients.csv` | `abc5923a0a12e5ce64abb27762136c6fb3de0ba49108851be077e9c56281907f` |
| `data/biosecurity_ration_stocks.csv` | `5ffa454e0b754f21aab8898ea9723c66b5d40857f36da2732c665fabfd04e42f` |

### Deterministically Generated Lean Witness Modules (`RobustFormulation/`)

| Module | CLI Flag | SHA-256 |
| :--- | :--- | :--- |
| `RobustFormulation/Witnesses.lean` | `--emit` | `5d565cfbfd1bf0db89f2be8e985e0fbba7c84d05876a8e55918f3c4485d8413b` |
| `RobustFormulation/Phase4Witnesses.lean` | `--emit-phase4` | `141f3fbba9107b96ce146537eb001c206b418cb009e9e90bef892199604de444` |
| `RobustFormulation/Phase5Witnesses.lean` | `--emit-phase5` | `edbce171fffbb13f1483ea79a360fbc04972e984bd605bb26ded908e8a1b1328` |
| `RobustFormulation/Phase6Witnesses.lean` | `--emit-phase6` | `e2ab8d821a04508be9ba450fbd27cff938744900148c5d7f9821f36131f1c6a5` |
| `RobustFormulation/Phase7Witnesses.lean` | `--emit-phase7` | `d24db0499249bcab396bd5e27975ab8329d50be5280c46b8c001ca84cc12b39c` |
| `RobustFormulation/Phase8Witnesses.lean` | `--emit-phase8` | `10e2d844f9ccabd2d038489053ded5f865bf06a47ef6a14f2fa8c1a15a149a44` |
| `RobustFormulation/Phase8_1Witnesses.lean` | `--emit-phase8-1` | `59b6c282f73cff12433e2347933bda0364b4d9f380fa5390389dc9e4a338dfc9` |
