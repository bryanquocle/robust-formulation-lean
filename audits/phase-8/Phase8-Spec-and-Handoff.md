# Phase 8 Implementation Handoff for Claude Code (`Option 8A`)

**Date:** 2026-12-15
**Architect & Auditor:** Gemini
**Repository Base:** `6ad6619` (Phases 1–7 Closed) + Phase 8 spec-freeze commit on local `main`
**Contract:** `SPEC.md §11` & `data/biosecurity_ration_stocks.csv`
**Primary Anchors:** **Sphere Handbook (2018)** (`≥ 2,100 kcal`, `≥ 10%` protein energy, `≥ 17%` fat energy, `≥ 500 µg RAE` Vit A), **NASEM/IOM DRI (2001)** (`≤ 3,000 µg RAE` Vit A UL), **WHO/FAO/UNU (2007, TRS 935)** (`≥ 1.8 g/day` lysine = `30 mg/kg × 60 kg`), **WHO (2015)** (`≤ 50 g/day` refined sugar), **FDA CPG Sec. 555.400 / `21 U.S.C. 342(a)(1)`** (`≤ 20 ppb` total aflatoxins + anti-blending quarantine), **FDA 2010 DON Guidance** (`≤ 1,000 ppb` per lot), **JECFA 72nd Meeting (2010)** (`≤ 60 µg/day` chronic DON PMTDI)
**Constraint:** Core Lean `v4.36.0` only (**zero Mathlib**, **zero `sorry`**, **zero `admit`**, **zero `native_decide` / `ofReduceBool`**, standard axioms `[propext, Classical.choice, Quot.sound]` only); Python `C:\Users\bryan\anaconda3\python.exe` (**Python `3.9.7`**, SciPy `1.7.1`). Do **not** push to GitHub.

---

## 1. Non-Negotiable Architectural Proof Rule

Phase 8 extends the category-agnostic `SlabCore` architecture to **biosecurity food defense and emergency ration adequacy under supply shock** on **untouched `SlabCore.lean`**:
- `RobustFormulation/BiosecurityRation.lean` must import **ONLY** `RobustFormulation.SlabCore` and `RobustFormulation.Checker` (no imports of meat, dairy, or CPG modules; zero references to `FSISLimits`, `IngredientBox`, `DairyLimits`, `DairyStream`, `CpgLimits`, `CpgIngredient`, `Witnesses`, `Phase4Witnesses`, `Phase5Witnesses`, `Phase6Witnesses`, or `Phase7Witnesses`). Enforce this in `python/test_solve_and_emit.py`.
- **Zero edits** to `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, all Phase 1–7 Lean modules, all Phase 1–7 CSVs, `SPEC.md`, `data/biosecurity_ration_stocks.csv`, and all `audits/`.
- Preserve all **30 frozen Phase 1–7 benchmark rationals** (12 meat + 8 dairy + 10 CPG) byte-identically on witness regeneration.

---

## 2. Exact Lean Module & Theorem Obligations

### Module 1: `RobustFormulation/BiosecurityRation.lean`

*(Prefix domain identifiers cleanly with `bio` / `Bio` / `b` so the module coexists with Phases 1–7 in `RobustFormulation`.)*

1. **Domain Types:**
   - `inductive BioRole | cerealWheat | cerealMaize | legumePulse | oilFortified | sugarStaple | premixFortif | resilientProtein deriving Repr, DecidableEq, BEq`
   - `structure BioCommodity where`
     - `name : String`, `role : BioRole`
     - `fat protein availCarb fiber moisture residual : Interval`
     - `lysine vitA aflatoxin don : Interval`
       *(Units: proximate fractions in `[0,1]`, `lysine` `g/kg`, `vitA` `µg RAE/kg`, `aflatoxin` `ppb`, `don` `ppb`)*
     - `costPerKg : Rat`
     `deriving Repr, DecidableEq`
   - `structure BioComp where` (`fat protein availCarb fiber moisture : Rat`) `deriving Repr, DecidableEq`
   - `structure BioLimits where`
     - `minRationKg maxRationKg minKcal minProtShare minFatShare minLysineG minVitAUg maxVitAUg maxDonUg maxMoisture maxSugarKg maxLotAflatoxinPpb maxLotDonPpb : Rat`
     `deriving Repr, DecidableEq`
   - `def defaultBioLimits : BioLimits :=`
     - `minRationKg := 1/4` (`0.25 kg`), `maxRationKg := 13/20` (`0.65 kg`)
     - `minKcal := 2100`, `minProtShare := 1/10`, `minFatShare := 17/100`
     - `minLysineG := 9/5` (`1.8 g/day`), `minVitAUg := 500`, `maxVitAUg := 3000`
     - `maxDonUg := 60`, `maxMoisture := 3/25` (`12%`), `maxSugarKg := 1/20` (`50 g/day`)
     - `maxLotAflatoxinPpb := 20`, `maxLotDonPpb := 1000`
   - `def baselineCaps : List Rat := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 0]`
   - `def shockCaps : List Rat := [7/20, 7/20, 0, 2/25, 1/20, 1/100, 0]`
   - `def rescueCaps : List Rat := [7/20, 7/20, 0, 2/25, 1/20, 1/100, 3/50]`
   - `structure BioDepotSpec where` (`batchPersons : Rat`, `taus : List Rat`) `deriving Repr, DecidableEq`
   - `def defaultBioDepot : BioDepotSpec := ⟨1000, [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 0]⟩`
     *(1,000-person-day batch: `±1 kg` sacks on wheat/corn/lentils, `±0.2 kg` oil jerrycan, closed `0` bins on sugar and microbial protein, `±0.02 kg` premix scoop.)*
   - `abbrev BioRation := List (BioCommodity × Rat)` *(each weight is `kg/person-day`, free total sum in `[minRationKg, maxRationKg]`)*
   - *(Docstring on `defaultBioLimits` must list the primary Sphere/WHO/NASEM/FDA/JECFA anchors AND the explicit TCB exclusions from `SPEC.md §11.2`.)*

2. **5-Coordinate Proximate `SlabBox 5` + Trace Biosecurity Screening:**
   - `BioCommodity.toSlabBox`: builds `SlabBox 5` over `[fat, protein, availCarb, fiber, moisture]` with `sumLo := 1 - s.residual.hi` and `sumHi := 1 - s.residual.lo`.
   - `BioComp.InBioSlab s` & `RealizesBio b r` (proximate coordinates inside `SlabBox 5` + trace realizations `lysVec i ∈ b[i].lysine`, `vitAVec i ∈ b[i].vitA`, `aflVec i ∈ b[i].aflatoxin`, `donVec i ∈ b[i].don`).
   - `BioLinCoeff` (`fat protein availCarb fiber moisture : Rat`), with:
     - `kcalK := ⟨9000, 4000, 4000, 0, 0⟩`
     - `protShareK := ⟨-9, 36, -4, 0, 0⟩` *(Note: `k · c ≥ 0 ↔ 4000*prot ≥ (1/10)*(9000*fat + 4000*prot + 4000*carb)`, generalized safely or specialized cleanly for `minProtShare = 1/10` / `minFatShare = 17/100` — if parametrized, use general coefficient `protShareK (p : Rat) := ⟨-9000*p, 4000*(1 - p), -4000*p, 0, 0⟩` or integer-scaled `⟨-9, 36, -4, 0, 0⟩` proved equivalent to `4000 * prot ≥ minProtShare * kcal`! Note: `fatShareK (f : Rat)` works analogously; `⟨747, -68, -68, 0, 0⟩ = 100 * (9*(1-17/100)*fat - ...)` or simply `10 * ...`)*
     - `moistureK := ⟨0, 0, 0, 0, 1⟩`
     - `bSlabUpper`, `bSlabLower`, `bBoxUpper`, `bBoxLower` delegated directly to `SlabCore`, with `bEval_le_slabUpper` and `bSlabLower_le_eval`.
   - Physical & Quarantine Screening (`checkBioCommodityValid lim s`):
     - Proximate + residual intervals in `[0, 1]`, `lo ≤ hi` on all intervals, `0 ≤ lysine.lo`, `0 ≤ vitA.lo`, `0 ≤ aflatoxin.lo`, `0 ≤ don.lo`, `0 ≤ costPerKg`
     - **Containment invariant:** `s.lysine.hi ≤ 1000 * s.protein.lo` (prove `bioLysine_le_protein`: every admissible lot has `lys / 1000 ≤ protein`)
     - **Layer-1 Quarantine Gates:** `s.aflatoxin.hi ≤ lim.maxLotAflatoxinPpb` AND `s.don.hi ≤ lim.maxLotDonPpb`
     - `checkSlabBoxValid s.toSlabBox`
   - `bioTrimName` (ASCII `Char.isWhitespace` dropWhile, matching kernel-reducible Phase 6/7 boundary), `checkBioLimitsValid`, `checkBioLineValid`, `checkBioDuplicatesConsistent`, `checkBioRationValid` + constructive non-emptiness theorem `checkBioRationValid_nonempty` via `SlabCore.exists_inSlab`.

3. **Compliance, Bridges, Anti-Blending Theorem & 18-Row Canonical LPs:**
   - `BioCompliant lim caps b r lys vitA afl don`:
     - All weights `≥ 0`, `bioWeightSum b ≥ lim.minRationKg` and `≤ lim.maxRationKg`, caps `∀ i, b[i].2 ≤ caps[i]` (with `b.length = caps.length`), trace vector memberships (`lys i ∈ b[i].1.lysine`, etc.), `checkBioCommodityValid` on every lot, `kcal ≥ lim.minKcal`, `4000 * prot ≥ lim.minProtShare * kcal`, `9000 * fat ≥ lim.minFatShare * kcal`, `∑ x_i * lys i ≥ lim.minLysineG`, `lim.minVitAUg ≤ ∑ x_i * vitA i ≤ lim.maxVitAUg`, `∑ x_i * don i ≤ lim.maxDonUg`, average moisture `∑ x_i * mois_i / ∑ x_i ≤ lim.maxMoisture`, `sugarStaple ≤ lim.maxSugarKg`.
   - **Anti-Blending Theorem (`bioCompliant_avgAflatoxin_le`):** Prove that if every lot clears Layer-1 quarantine (`afl i ≤ s.aflatoxin.hi ≤ lim.maxLotAflatoxinPpb`) and `0 < bioWeightSum b`, then the blended ration's weighted-average aflatoxin satisfies `∑ x_i * afl i / ∑ x_i ≤ lim.maxLotAflatoxinPpb` (`≤ 20 ppb`).
   - **18-Row `bioRow lim caps stocks`:**
     - `0`: `-1` (`-maxRationKg`)
     - `1`: `+1` (`minRationKg`)
     - `2`: `kcalK.bSlabLower` (`minKcal = 2100`)
     - `3`: `protShareK.bSlabLower` (`0`, exact ratio cleared against `4000*prot - minProtShare*kcal`)
     - `4`: `fatShareK.bSlabLower` (`0`, exact ratio cleared against `9000*fat - minFatShare*kcal`)
     - `5`: `s.lysine.lo` (`minLysineG = 9/5`)
     - `6`: `s.vitA.lo` (`minVitAUg = 500`)
     - `7`: `-s.vitA.hi` (`-maxVitAUg = -3000`)
     - `8`: `-s.don.hi` (`-maxDonUg = -60`)
     - `9`: `lim.maxMoisture - moistureK.bSlabUpper` (`0`)
     - `10`: `-ind .sugarStaple` (`-maxSugarKg = -1/20`)
     - `11..11+stocks.length-1`: `-δ_{ij}` (`-caps[j]`)
   - `buildBioSlabLP`, `buildBioBoxLP`, `buildBioMassLP` (exact same `A, b` with unit objective `[1, 1, ..., 1]` for minimum airlift mass!), bidirectional soundness/completeness bridges (`bioSlabLP_feasible_endpoints`, `bioSlabLP_of_endpoints`, `bioSlabLP_farkas_sound`, `bioBoxLP_*`), `checkBioSlabOptimal`, `checkBioSlabPoR`, `evaluateBio`, **length-guarded** `evaluateBioWithFarkas` (must guard **BOTH** `xs.length = stocks.length` AND `caps.length = stocks.length` before calling `bioRationOf`, proving `_length_mismatch` and `_length`), plus Tier 2 `checkFrozenBioBenchmark` / `evaluateFrozenBioBenchmark` (binding `defaultBioLimits` and `baselineCaps`, or parametrized `caps` if shared cleanly with Shock/Rescue).

4. **`1,000`-Person-Day Depot Scooping & Exact Nonnegative MassBox (`P5-03` Clean From Day 1):**
   - `checkBioDepotValid`: `0 < batchPersons`, `all (0 ≤ ·) taus`, `taus.sum < 1` (not strictly required for free mass, but require `taus.length = stocks.length` and positive mass guard `∀ j, ...` below).
   - **Scale LP (`buildBioScaleLP`):**
     - Requires `0 ≤ (caps[j] - taus[j])`? Better: shifts row `i` RHS by `∑ |A_{ij}| * τ_j` (explicitly: rows `0..17`, using `∑ |maxMoisture - mois_{ub,j}| * τ_j` for row `9` via `SlabCore.massBox_ratio_le`, and for closed bins `taus[j] = 0` sets cap RHS row `11+j` to `0`, enforcing `x_j = 0`).
   - **Exact Nonnegative MassBox (`checkBioDepotBatch`):**
     - For `m` in `[masses[j] - P * τ_j, masses[j] + P * τ_j]` (where `P = depot.batchPersons`, `masses[j]` in kg for `P` person-days):
       1. Enforce `masses.length = stocks.length` and `caps.length = stocks.length` and `0 < depot.batchPersons`;
       2. Enforce `∀ j, depot.batchPersons * depot.taus[j] ≤ masses[j]` (`0 ≤ m_j` for every corner of the box — **eliminates `P5-03` negative-mass conservatism**);
       3. Enforce closed-bin rule: `depot.taus[j] = 0 → masses[j] = 0` (`sugar` & `microbial_protein` chutes closed);
       4. Prove `checkBioDepotBatch_nonempty` (the nominal vector `masses` itself lies inside its own box with `0 < ∑ masses`, so soundness is never vacuous) and `checkBioDepotBatch_sound` (`BioCompliant` on every per-person normalized weighing `m / depot.batchPersons` inside the depot box, using `SlabCore.massBox_ratio_le` for average moisture `≤ 12%`).
   - `checkBioOnGrid (gridDen : Nat) (masses : List Rat) : Bool` (`gridDen = 10` for `0.1 kg`), `canonicalBioRoles`, `checkBioNamesTrimmedDistinct`, Tier 2 `checkDesignatedBioDepotBatch` / `evaluateDesignatedBioDepotBatch` (returning `.invalid` on any precondition failure).

### Module 2: `RobustFormulation/Phase8Witnesses.lean` (generated by `python/solve_and_emit.py --emit-phase8`)
Emit all 12 benchmark certificates (`decide +kernel` verified, zero `sorry`), Tier 3 `checkFrozenBioDepotSheet` / `evaluateFrozenBioDepotSheet` (explicitly documented as certifying **any** valid `0.1 kg`-grid `1,000`-person-day sheet over `stocks7` with `defaultBioLimits`, `baselineCaps`, `defaultBioDepot`), plus explicit worst-case margins and out-of-box `1/28 kg ≈ 35.714 g` wheat sensitivity docstring on `bio_depot_sound`.

### Module 3: `RobustFormulation/Phase8Regressions.lean` + `AxiomAudit.lean` + `RobustFormulation.lean`
Include kernel-checked regressions for:
- Empty `SlabBox 5` rejected (`checkBioLineValid = false`), `lysine.hi > 1000 * protein.lo` rejected, `aflatoxin.hi = 21 > 20` rejected;
- Length-mismatch guards on `evaluateBioWithFarkas` (extra/short `xs` AND mismatched `caps.length`), returning `.invalid` even when a valid Farkas ray is supplied;
- Compact 5-row Shock S1 pure-lysine Farkas ray (`y_5=1, y_11=12/5, y_12=9/5, y_13=15, y_17=36`, proving `y^T A = 0` and `y^T b = 33/100`);
- Case B adverse COA lot failures vs slab survival;
- Case D1 illegal dilution (`35 ppb` cornmeal rejected as `.invalid`), Case D2a (`[2, 3, 5, 7, 8]`), Case D2b DON-PMTDI-only (`[8]`);
- Closed-bin rejection (`sugar > 0` on `defaultBioDepot` → `.invalid`), `x_j < P * τ_j` rejection (`premix = 0.01 kg < 0.02 kg` → `.invalid`), permuted role order rejected by designated Tier 2;
- Exact `1/28 kg` out-of-box wheat sensitivity: `+35 g` passes worst DON `≤ 60 µg/day`, `+36 g` exceeds `60 µg/day`.

---

## 3. Target Verified Benchmarks (`data/biosecurity_ration_stocks.csv`, `ε = 0`)

All 30 frozen Phase 1–7 rationals (12 meat + 8 dairy + 10 CPG) must remain untouched. All 12 Phase 8 targets below must match identically:

| # | Witness / Scenario | Exact Value | Notes / USD or Physical Meaning |
| :--- | :--- | :--- | :--- |
| 1 | Nominal optimum (`baselineCaps`) | `150014473957/444962700000` | `$0.337139/person-day` |
| 2 | Independent-box optimum | `145175334333/310184628250` | `$0.468029/person-day`; Box PoR `1474728563407594091/11266986913029900000` (`+$0.130889`) |
| 3 | `SlabBox 5` optimum | `282834276453/631313576500` | `$0.448009/person-day`; Slab PoR `62289058445027051779/561821987092193100000` (`+$0.110870`) |
| 4 | Box over-conservatism removed | `15681258557671753509/783295068143321744500` | `$0.020020/person-day` (`15.30%` of Box PoR; fails box row `[2]` `kcal` only) |
| 5 | Tight airlift (`M_max = 14/25 = 0.56 kg`) | `11344722786627/24717026694370` vs infeasible | Box Farkas-infeasible; `SlabBox 5` `.verified` at `$0.458984/person-day` |
| 6 | Case B adverse COA lot | `202249/2730` DON, `19621927366/66744405` VitA, `67897/45500` Lys vs `60, 500, 436921381299/157828394125` | Nominal fails DON (`74.08 > 60`), VitA (`293.99 < 500`), Lys (`1.4922 < 1.8`), kcal; Slab passes |
| 7 | Shock S1 / Case C (`shockCaps`) | `.infeasible` | Legume quarantine certified via solver Farkas ray + compact 5-row pure-lysine ray (`33/100`) |
| 8 | Rescue R1 min-cost (`rescueCaps`) | `40012614868347/75707063600000` | `$0.528519/person-day`; **Cost of Shock** `7695908883931935604491/95589794175257930800000` (`+$0.080510`) |
| 9 | Rescue R1 min-mass (`rescueCaps`) | `887728901127/1783815116000` | `0.497657 kg/person-day` minimum airlift weight |
| 10 | `1,000`-person-day Scale LP (`defaultBioDepot`) | `11430027852967/25252543060000` | `$0.452629/person-day`; `x_j ≥ τ_j` on all 5 open bins, `0` on closed bins `4, 6` |
| 11 | `0.1 kg`-grid `1,000`-person-day Depot Sheet | `[51, 349, 688/5, 95/2, 0, 8/5, 0]` kg (`90761/200000`) | `$0.453805/person-day`; all 3 tiers `.verified`; worst DON `5999/100 µg/day` (`1/28 kg` wheat sensitivity) |
| 12 | Case D (Food Defense) | D1 `.invalid`, D2a `[2,3,5,7,8]`, D2b `[8]` | `35 ppb` cornmeal quarantine despite `5027/276 ≈ 18.21 ppb` blend; DON PMTDI `76 > 60 µg/day` |

---

## 4. Python Pipeline (`--emit-phase8`) & Day-1 Gate-3 Hardening Checklist

Implement the Phase 8 block cleanly in `python/solve_and_emit.py` and `python/test_solve_and_emit.py` with **all Phase 5–7 Gate 3 protections baked in from Day 1**:
1. **Immutable `Python 3.9.7` Dataclasses:** Use **manual `__slots__`** on `@dataclass(frozen=True)` `BioCommodity`, `BioLimits`, `BioDepotSpec` so `vars()` raises `TypeError` and `dataclasses.replace(...)` works safely.
2. **Strict Shape & Vector Guards:** Add `bio_interval_valid`, `bio_commodity_shape_valid` (5 proximate intervals + residual + 4 trace intervals), `bio_coeff` (`len == 5`), `bio_slab` (raises `ValueError` unless 5 coords + 2-ended intervals), and `nominal_bio` (raises `ValueError` unless 5 nominals in `[0,1]` with `sum ≤ 1` and nonnegative trace nominals), returning `False` cleanly (no `IndexError`) in `bio_line_valid`.
3. **Exact `Fraction` CSV Ingestion (`validate_bio_csv`):** Parse every number directly with `Fraction` before any sum or comparison (never `decimal`-context-sensitive). Enforce exact `BIO_HEADERS` + optional `notes`, reject `None in row` (surplus data cells), reject quotes/backslashes/`Cc`/`Cf`/invisible-only names, detect `NFC` duplicates, enforce `sum(5 nominals) + residual_nom == 1`, `lo ≤ nom ≤ hi`, `lysine_max <= 1000 * protein_min`, `aflatoxin_max <= 20`, and `don_max <= 1000`.
4. **Single-Pass Witness Emission + Provenance (`run_pipeline_phase8`):** Verify `re.findall(r"@@([a-z0-9_]+)@@", LEAN_TEMPLATE_P8)` equals `tok.keys()`, substitute in a **single `re.sub` pass** (never rescan substituted commodity names), and set `provenance` to `"data/biosecurity_ration_stocks.csv"` only when `tuple(stocks) == FROZEN_BIO_STOCKS`, otherwise marking `"CUSTOM CSV, differs from FROZEN_BIO_STOCKS"`.
5. **Comprehensive `python/test_solve_and_emit.py` Suite (`Phase8Tests` + `Phase8Pipeline`):** Cover import isolation, all 12 benchmarks, 600 seeded exact `SlabBox 5` vs vertex Monte-Carlo checks, malformed 4-/6-coord & bad-interval guards, `lot_@@nominal_float@@` single-pass emission, `__slots__` `vars()` rejection, strict CSV schema/Unicode rejection, and byte-identical regeneration across **all 6 witness files**.

---

## 5. Verification Commands & Definition of Done

```powershell
Set-Location C:\Users\bryan\dev\robust-formulation-lean
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build                                         # 0 warnings, exit 0
lake env lean RobustFormulation/AxiomAudit.lean    # standard axioms only, 0 sorryAx/ofReduceBool/native_decide
lake env lean audits/phase-5/Phase5Attack.lean     # exit 0
lake env lean audits/phase-6/Phase6Attack.lean     # exit 1 (7 expected errors)
lake env lean audits/phase-7/Phase7Attack.lean     # exit 0
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py  # 0 skips
```

- Verify **all 6 witness files** (`Witnesses.lean`, `Phase4Witnesses.lean`, `Phase5Witnesses.lean`, `Phase6Witnesses.lean`, `Phase7Witnesses.lean`, `Phase8Witnesses.lean`) regenerate byte-identically and all **42 benchmark targets** (12 meat + 8 dairy + 10 CPG + 12 biosecurity) match `SPEC.md`.
- Keep `STATE.md` under `60` lines, append an entry to `DECISIONS.md`, commit cleanly on local `main` (do **not** push to GitHub), and hand back to Gemini for the Phase 8 closeout audit.
