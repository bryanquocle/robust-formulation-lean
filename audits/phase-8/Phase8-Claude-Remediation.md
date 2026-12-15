# Phase 8 Gate 3: Claude Code Remediation Handoff (`Option 8A` + `Option C`)

**Date:** 2026-12-15
**From:** Gemini (Independent Auditor & Architect)
**Baseline:** `a051b0e` (`Phase 8 Gate 3` audit commit on top of `f4ba6f2`; freeze `1caf47d`)
**Adjudication Reference:** `audits/phase-8/Phase8-Gemini-Adjudication.md`
**Toolchain:** `leanprover/lean4:v4.36.0` (core only, zero Mathlib, zero `sorry`/`admit`/`native_decide`/`ofReduceBool`, standard axioms only); Python `C:\Users\bryan\anaconda3\python.exe` (**Python `3.9.7`**, SciPy `1.7.1`)

---

## 1. Permitted vs. Frozen Files

- **MAY MODIFY:**
  - `RobustFormulation/BiosecurityRation.lean` (must continue importing **ONLY** `RobustFormulation.SlabCore` and `RobustFormulation.Checker`)
  - `RobustFormulation/Phase8Witnesses.lean` (ONLY via `& "C:\Users\bryan\anaconda3\python.exe" python/solve_and_emit.py --emit-phase8 RobustFormulation/Phase8Witnesses.lean`)
  - `RobustFormulation/Phase8Regressions.lean`
  - `RobustFormulation/AxiomAudit.lean` (append `#print axioms` entries for all new theorems)
  - `python/solve_and_emit.py` (Phase 8 functions & `LEAN_TEMPLATE_P8` **ONLY**)
  - `python/test_solve_and_emit.py` (add `Phase8Gate3` tests; keep existing tests intact)
  - `SPEC.md` (**ONLY** append additive **`§11.5`** addendum documenting Option C `sphere2018BioLimits` and `P8-01`/`P8-02a`/`P8-03`/`P8-08` scope clarifications; **zero edits** to `§1–§10` or historical numbers in `§11.1–§11.4`)
  - `STATE.md` (`< 60` lines), `DECISIONS.md`
- **MUST PRESERVE UNTOUCHED (`git diff a051b0e HEAD` MUST BE EMPTY):**
  - `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`
  - All Phase 1–7 Lean modules (`BoxRobust`, `RobustLP`, `CoupledSimplex`, `ResidualSlab`, `OperationalMargins`, `DairyStandardization`, `CpgLabeling`, `Witnesses`, `Phase4..7Witnesses`, `Phase2..7Regressions`)
  - All `data/*.csv` (`data/biosecurity_ration_stocks.csv` stays frozen)
  - All `audits/**` (`Phase8Attack.lean` and `Phase8-Handoff.md` stay immutable historical baseline evidence)
- **Invariant Numerical Targets:** Preserve ALL **30 frozen Phase 1–7 rationals** AND ALL **12 historical `500 µg` Phase 8 rationals** identically. Do **not** push to GitHub. Hand back to Gemini for closeout audit.

---

## 2. Prioritized Implementation Plan

### Track A — Blocking Python Input Integrity (`Priority 1`)

#### Task A1 (`P8-04`, `P8-G01`): Eliminate Iterator Consumption & Silent Zero-Padding Across All Phase 8 Python Entry Points
- **Files:** `python/solve_and_emit.py`, `python/test_solve_and_emit.py`
- **Required Behavior:**
  1. Add small local Phase 8 helpers (e.g., `_bio_seq(x, label)` and `_bio_fracs(x, label)`): materialize iterables **exactly once** to a `tuple` (rejecting non-iterable inputs and rejecting `str`/`bytes` if accidentally passed as sequences), never re-reading `caps`, `ss`, `xs`, or `masses`.
  2. Fix **`bio_rows(lim, caps, ss, box=False)`**: materialize `ss = _bio_seq(ss)` and `caps = _bio_fracs(caps)`; **raise `ValueError`** if `len(caps) != len(ss)` (never silently zero-pad with `Fraction(0)`!).
  3. Fix **`bio_failed_rows(lim, caps, ss, xs, box=False)`**: materialize `ss`, `caps`, `xs`; call `require_bio_stocks(lim, caps, ss)` (or check `len(xs) == len(ss)` and `len(caps) == len(ss)` raising `ValueError` on any length mismatch or invalid inputs — never silently return `[]` on 8-element `xs`!).
  4. Materialize inputs **once** at entry and pass the materialized `tuple` downstream in all remaining Phase 8 entry points so iterators/generators never silently fail, consume twice, or raise unexpected `TypeError`:
     - `bio_duplicates_consistent(ss)`, `bio_stocks_valid(lim, caps, ss)`, `require_bio_stocks(lim, caps, ss)`
     - `build_bio_lp(lim, caps, ss, box=False, mass=False)`
     - `evaluate_bio(lim, caps, ss, xs)` (only evaluate `bio_rows` once instead of twice!)
     - `bio_depot_valid(ss, depot)`
     - `build_bio_scale_lp(lim, caps, ss, depot)`
     - `bio_depot_inputs_valid(lim, caps, ss, depot, masses)`
     - `bio_depot_failures(lim, caps, ss, depot, masses)`
     - `check_bio_depot_batch(lim, caps, ss, depot, masses)` (avoid double-validation on consumed iterators)
     - `bio_names_trimmed_distinct(ss)`
     - `check_designated_bio_depot_batch(lim, caps, ss, depot, masses)`
     - `check_frozen_bio_depot_sheet(ss, masses)` (materialize `ss = tuple(ss)` and `masses = tuple(Fraction(m) for m in masses)` so `iter(S)` and `iter(B)` work identically to tuples!).
  5. Note: Do **not** alter frozen Phase 1–7 helpers.
- **Expected Outcomes:**
  - `build_bio_lp(L, iter(C), S)` matches `build_bio_lp(L, C, S)` identically (feasible `status == 0`, same `b[11:] == [-c for c in C]`).
  - `build_bio_scale_lp(L, iter(C), S, P)` matches `(L, C, S, P)`.
  - `check_bio_depot_batch(L, iter(C), iter(S), P, iter(B)) == True`; `check_designated_bio_depot_batch(L, iter(C), iter(S), P, iter(B)) == True`; `check_frozen_bio_depot_sheet(iter(S), iter(B)) == True`; `bio_depot_failures(L, iter(C), iter(S), P, iter(B)) == []`.
  - `bio_rows(L, C[:3], S)` and `bio_failed_rows(L, C, S, unit + [1])` raise `ValueError`.
  - `evaluate_bio(L, C, S, unit + [1]) == "invalid"`.

---

### Track B — Scientific Specification Corrections (`Priority 2`)

#### Task B1 (`P8-01` — Option C): Preserve Historical `500 µg` Benchmark & Add Designated Sphere 2018 (`550 µg`) Profile
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `python/solve_and_emit.py` (`LEAN_TEMPLATE_P8`), `RobustFormulation/Phase8Witnesses.lean` (via `--emit-phase8`), `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `SPEC.md` (`§11.5`), `python/test_solve_and_emit.py`
- **Required Lean Additions (`BiosecurityRation.lean`):**
  1. Update `defaultBioLimits` docstring cleanly: explicitly document `minVitAUg := 500` as the **historical Phase 8 `500 µg` / Sphere 2011 house profile** (preserved for the historical 12-target benchmark ledger), and cite **Sphere Handbook (2018), Appendix 6 (PDF p. 260)** for `550 µg RAE` (`53 g` / `10%` protein, `40 g` / `17%` fat, `2,100 kcal`).
  2. Add **`def sphere2018BioLimits : BioLimits := { defaultBioLimits with minVitAUg := 550 }`** (`Sphere Handbook 2018 Appendix 6` initial population-planning Vitamin A `550 µg RAE/day`).
  3. Add **`def isDesignatedSphere2018Limits (lim : BioLimits) : Bool := decide (lim = sphere2018BioLimits)`**, **`checkDesignatedSphere2018DepotBatch`**, **`evaluateDesignatedSphere2018DepotBatch`** (with `_sound`, `_length`, `_verified_sound` matching Tier 2 exact contracts for `sphere2018BioLimits`).
- **Required Witness Additions (`LEAN_TEMPLATE_P8` -> `Phase8Witnesses.lean` via `--emit-phase8`):**
  1. Preserve **all 12 historical `500 µg` certificates and exact theorems completely unchanged** (`nominalCert`, `boxCert`, `slabCert`, `tightCert`, `rescueCert`, `massCert`, `scaleCert`, `bioDepotSheet`, `Case B`, `Shock S1`, `Case D`).
  2. Add a clean new section `## Sphere Handbook 2018 (550 µg Vitamin A) profile (Option C)`:
     - `def Lsphere : BioLimits := sphere2018BioLimits`
     - Certificates & `decide +kernel` checks for `sphereNominalCert`, `sphereBoxCert`, `sphereSlabCert`, `sphereScaleCert`, `sphereRescueCert`, `sphereMassCert`, and the `0.1 kg` depot sheet `sphereDepotSheet : List Rat := [51, 349, 1377/10, 237/5, 0, 19/10, 0]`:
       - Nominal: `151816069207/444962700000` (`$0.341188/person-day`)
       - Box: `293805435141/620369256500` (`$0.473598/person-day`)
       - Slab: `71587451082/157828394125` (`$0.453578/person-day`)
       - Scale: `11570648967967/25252543060000` (`$0.458197/person-day`, `x_j ≥ τ_j` on all 7 bins)
       - Depot sheet: `91833/200000` (`$0.459165/person-day`, worst VitA `557.68 µg ≥ 550`, `DON = 59.995 ≤ 60`, `protShare` slack `859/10000`, `kcal = 2100.0448`, `cornCap = 0`)
       - Rescue min-cost: `40434620271747/75707063600000` (`$0.534093/person-day`)
       - Rescue min-mass: `888004455877/1783815116000` (`0.497812 kg/person-day`)
     - Tier 3 frozen Sphere 2018 wrappers: `checkFrozenSphere2018DepotSheet` / `evaluateFrozenSphere2018DepotSheet` + `_sound` / `_verified_sound` + negative regression `evaluateFrozenSphere2018DepotSheet bioDepotSheet = .indeterminate` (historic `500 µg` sheet fails Row `6` at `510.18 < 550 µg`!).
  3. Add `SPHERE_2018_BIO_LIMITS` & `SPHERE_2018_DEPOT_SHEET` + `check_designated_sphere2018_depot_batch` / `check_frozen_sphere2018_depot_sheet` in Python.

#### Task B2 (`P8-02a`): Parameterized Fiber-Energy Functionals & Conservatism Scope Correction
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `python/solve_and_emit.py`, `SPEC.md §11.5`
- **Required Changes:**
  1. Correct docstrings in `BiosecurityRation.lean` (`bKcalK`, `bProtShareK`, `bFatShareK`) and `LEAN_TEMPLATE_P8`: explicitly state that `0 kcal/g` on fiber is conservative **only** for the minimum total-energy floor (Row `2`) and is **anti-conservative** for minimum energy shares (`protShare`, `fatShare`), because fermentable fiber raises total metabolizable energy (e.g., `2 kcal/g` = `2,000 kcal/kg` per FAO FNP 77).
  2. Add general parameterized helpers in `BiosecurityRation.lean`:
     - `def bKcalKWith (fibKcal : Rat) : BioLinCoeff := ⟨9000, 4000, 4000, fibKcal, 0⟩`
     - `def bProtShareKWith (p fibKcal : Rat) : BioLinCoeff := ⟨-9000 * p, 4000 * (1 - p), -4000 * p, -fibKcal * p, 0⟩`
     - `def bFatShareKWith (f fibKcal : Rat) : BioLinCoeff := ⟨9000 * (1 - f), -4000 * f, -4000 * f, -fibKcal * f, 0⟩`
     - Prove `bKcalKWith 0 = bKcalK`, `bProtShareKWith p 0 = bProtShareK p`, `bFatShareKWith f 0 = bFatShareK f`, `bProtShareKWith_eval`, and `bFatShareKWith_eval`.
  3. Regress the `P8-02` `corner 0` lot (`[50, 350, 683/5, 477/10, 0, 81/50, 0]` on `lots`): kernel-check that under `fibKcal = 0`, `bRealSum (bProtShareKWith (1/10) 0) ... = 1/10000 ≥ 0`, whereas under FAO FNP 77 `fibKcal = 2000`, `bRealSum (bProtShareKWith (1/10) 2000) ... < 0` (`≈ 9.734% < 10%`).

#### Task B3 (`P8-03`): Toxicological Scope & Regulatory Attribution Precision
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `python/solve_and_emit.py` (`LEAN_TEMPLATE_P8`), `SPEC.md §11.5`
- **Required Changes:**
  - Relabel Row `8` and `maxDonUg` docstrings cleanly: **parent-DON-only ration budget (`≤ 60 µg/person-day`, `60 kg` reference adult, zero background diet)**. Note explicitly that JECFA 72nd (2010, p. 11) set a **group PMTDI** (`1 µg/kg bw/day` for `DON + 3-Ac-DON + 15-Ac-DON`, excluding `DON-3-glucoside`, plus group ARfD `8 µg/kg bw`), so group-PMTDI equivalence requires external assays showing acetylated DON & background dietary exposure are covered. Note explicitly that FDA's `1 ppm` DON advisory applies specifically to finished human wheat products (`wheat_flour`), while enforcing `≤ 1,000 ppb` on non-wheat stocks is project screening policy.

---

### Track C — Formal Lean API & Physical-Domain Hardening (`Priority 3`)

#### Task C1 (`P8-06`): Continuous Scale Deployability Bridge (`checkBioScaleDeployable`)
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `RobustFormulation/Phase8Witnesses.lean`, `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`
- **Required Behavior:**
  - Preserve `buildBioScaleLP`, `bioScaleRhs`, `checkBioScaleOptimal`, and `scaleCert` untouched.
  - Add:
    - `def checkBioScaleDeployable (lim : BioLimits) (caps : List Rat) (ss : List BioCommodity) (depot : BioDepotSpec) (cert : PrimalDualCert) : Bool`: requires `checkBioScaleOptimal lim caps ss depot cert` ∧ `decide (0 < vsum ss.length (Vec.ofList cert.primal))` ∧ `allLt ss.length (fun j => decide (Vec.ofList depot.taus j ≤ Vec.ofList cert.primal j) && (decide (Vec.ofList depot.taus j ≠ 0) || decide (Vec.ofList cert.primal j = 0)))`.
    - Theorem **`checkBioScaleDeployable_implies_depot`**: proves that the scaled sheet `masses := cert.primal.take ss.length |>.map (depot.batchPersons * ·)` (with clean list-length alignment) satisfies `checkBioDepotBatch lim caps ss depot masses = true` AND the physical weighing soundness over `[P*x_j - P*τ_j, P*x_j + P*τ_j]`!
    - In `Phase8Witnesses.lean`, add `theorem scale_deployable : checkBioScaleDeployable Lbio baselineCaps stocks7 defaultBioDepot scaleCert = true := by decide +kernel`.
    - In `Phase8Regressions.lean`, prove `checkBioScaleDeployable` rejects the `P8-06` two-commodity `freeCert` (`= false`, while `checkBioScaleOptimal = true`).

#### Task C2 (`P8-10`): Combined Realized-Lot Compliance Predicate (`BioSlabLotCompliant` & `BioBoxLotCompliant`)
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`
- **Required Behavior:**
  - Clarify `BioCompliant` docstring: standalone `BioCompliant` checks ration/limit inequalities on supplied lots `r` and assumes lot membership (`RealizesBio` / `RealizesBioBox`) externally; end-to-end `BioSlabCompliant` / `BioBoxCompliant` universally quantify over `RealizesBio` / `RealizesBioBox`.
  - Add:
    - `def BioSlabLotCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) (r : List BioComp) (lys vitA afl don : List Rat) : Prop := RealizesBio b r ∧ BioCompliant lim caps b r lys vitA afl don`
    - `def BioBoxLotCompliant (lim : BioLimits) (caps : List Rat) (b : BioRation) (r : List BioComp) (lys vitA afl don : List Rat) : Prop := RealizesBioBox b r ∧ BioCompliant lim caps b r lys vitA afl don`
    - Theorems `bioSlabCompliant_iff_lot` and `bioBoxCompliant_iff_lot` (equivalence between universal quantification over all admissible lots and `BioSlabLotCompliant`/`BioBoxLotCompliant`).
    - Regress in `Phase8Regressions.lean`: on `P8-10`'s `weakFood`/`fake` witness, prove `¬ BioSlabLotCompliant Lbio [1] [(weakFood, 52/100)] fake [5] [1200] [0] [0]`.

#### Task C3 (`P8-07`): Explicit Positive-Energy Ratio Share Theorems
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`
- **Required Behavior:**
  - Preserve `0 ≤ lim.minKcal` in `checkBioLimitsValid` and document clearly that `bProtShareK`/`bFatShareK` express true percentage ratios (`minProtShare ≤ 4000·prot / kcal`, `minFatShare ≤ 9000·fat / kcal`) when `0 < bRealSum bKcalK b r` (discharged automatically when `0 < lim.minKcal`).
  - Prove theorems **`bioCompliant_protShare_ge`** and **`bioCompliant_fatShare_ge`**: given `BioCompliant lim caps b r lys vitA afl don` and `0 < bRealSum bKcalK b r`, conclude `lim.minProtShare ≤ (4000 * bRealSum bProteinK b r) / bRealSum bKcalK b r` and `lim.minFatShare ≤ (9000 * bRealSum bFatK b r) / bRealSum bKcalK b r`. Also prove the specialization under `0 < lim.minKcal`.

#### Task C4 (`P8-05`): Designated & Frozen Supply-Scenario Wrappers
- **Files:** `RobustFormulation/BiosecurityRation.lean`, `RobustFormulation/Phase8Witnesses.lean` (via `--emit-phase8`), `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `python/solve_and_emit.py`
- **Required Behavior:**
  - Clarify `checkFrozenBioBenchmark` docstring: binds `defaultBioLimits` and `baselineCaps` only (`stocks` are caller-supplied; frozen `stocks7` binding sits in `Phase8Witnesses.lean`).
  - Add Tier 2 scenario wrapper in `BiosecurityRation.lean`:
    - `def checkDesignatedBioScenario (lim : BioLimits) (caps : List Rat) (b : BioRation) : Bool`: requires `checkBioRationValid lim caps b && isCanonicalBioRoles (b.map (·.1)) && checkBioNamesTrimmedDistinct (b.map (·.1))` ∧ `checkBioSlabRobust lim caps b`, plus `evaluateDesignatedBioScenario` (returning `.invalid` if designation or input validity fails) with `_sound` theorem.
  - Add Tier 3 frozen scenario wrappers in `Phase8Witnesses.lean` (via `LEAN_TEMPLATE_P8`) bound to `Lbio` + `stocks7`:
    - `evaluateFrozenBaselineRation (xs : List Rat)` (`baselineCaps`)
    - `evaluateFrozenShockRation (xs : List Rat)` (`shockCaps`)
    - `evaluateFrozenRescueRation (xs : List Rat)` (`rescueCaps`)
    - Python mirror `check_designated_bio_scenario` and `evaluate_frozen_bio_scenario`.
  - Regress in `Phase8Regressions.lean`: duplicate-lentil ration (`dup`) and permuted-wheat/lentil shock (`perm`) return `.verified` generically yet `.invalid` under `evaluateDesignatedBioScenario`!

---

### Track D — Hygiene, Documentation Disclosures & Regressions (`Priority 4`)

#### Task D1 (`P8-11`): Reject Invisible / Combining-Mark-Only Identifiers in CSV Ingestion
- **Files:** `python/solve_and_emit.py`, `RobustFormulation/BiosecurityRation.lean` (comment only), `python/test_solve_and_emit.py`
- **Required Behavior:**
  - In `validate_bio_csv`: tighten line 3964 from `all(unicodedata.category(ch)[0] in ("C", "Z") for ch in name)` to **`all(unicodedata.category(ch)[0] in ("C", "Z", "M") for ch in name)`** (blocking variation selectors `\ufe0f`, combining-only names `\u0301`, while accepting international names with base letters + combining marks such as `maïs` or `e\u0301_blé`). Reject standalone leading combining marks or verify `unicodedata.category(name[0])[0] != "M"` too if helpful, while keeping `avoine_é` and valid `e\u0301` attached to a base character passing!

#### Task D2 (`P8-08`, `P8-09`, `P8-12`): Regulatory/Scientific Disclosures & Margin Regressions
- **Files:** `SPEC.md` (`§11.5`), `RobustFormulation/BiosecurityRation.lean`, `python/solve_and_emit.py` (`LEAN_TEMPLATE_P8`), `RobustFormulation/Phase8Regressions.lean`, `RobustFormulation/AxiomAudit.lean`, `python/test_solve_and_emit.py`
- **Required Updates:**
  1. **`P8-08`:** Cite `21 CFR § 117.110(b)` explicitly alongside `21 U.S.C. § 342(a)(1)` and FDA CPG Sec. 555.400. Clarify quarantine rejection reflects synthetic interval policy (not a legal adulteration ruling, verified COA, or bulk mycotoxin sampling adequacy per FAO Ch. 5), and weighted-average moisture `≤ 12%` does not verify water activity (`a_w`) or microbial shelf stability.
  2. **`P8-09`:** Update `bio_depot_sound` docstring in `LEAN_TEMPLATE_P8` to list ALL four tight physical margins (`DON`: `1/100 µg/day` / `1/28 kg` wheat; `protShare`: `1/10000 kcal/day` / `1/8982 kg` oil; `cornmeal` cap: `0 kg` at `349 + 1 = 350 kg`; `kcal`: `703/5000 kcal/day`) AND explicitly note that dividing by `1,000` assumes homogeneous mixing and equal portion division (individual portions varying by `±0.1%` preserve the mean while exceeding the `60 µg` DON corner). Add `Phase8Gate3` Lean regressions verifying the `1/8982 kg` oil `protShare` equality + `0.10 g`/`0.12 g` brackets and `cornmeal` cap equality (`350 kg` passes, `+0.1 g` fails Row `12`).
  3. **`P8-12`:** Clarify `< 0.03%` total trace mass is an observation on `biosecurity_ration_stocks.csv` (not a kernel invariant), `minLysineG` is gross lysine (no DIAAS/PDCAAS), RAE is activity not mass, `maxSugarKg` caps `.sugarStaple` role only, and `maxVitAUg` applies IOM's preformed-Vitamin-A UL conservatively to total RAE.

---

### Track E — Explicitly Deferred Research (DO NOT IMPLEMENT NOW)
- Universal Lean attainment theorem for `SlabBox 5`; interval fiber-energy (`[0, 2000] kcal/kg`) robust optimization; DIAAS/PDCAAS protein digestibility; cooking retention; full micronutrient panel; children/pregnant/lactating sub-population models; operational guardband optimization; bulk mycotoxin sampling variance; portion-level distributional robustness.

---

## 3. Verification Commands & Closure Criteria (Must All Pass)

```powershell
Set-Location C:\Users\bryan\dev\robust-formulation-lean
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"

lake build                                         # 0 warnings, exit 0
lake env lean RobustFormulation/AxiomAudit.lean    # standard axioms only, 0 sorryAx/ofReduceBool/native_decide
lake env lean audits/phase-5/Phase5Attack.lean     # exit 0
lake env lean audits/phase-6/Phase6Attack.lean     # exit 1 (7 expected errors)
lake env lean audits/phase-7/Phase7Attack.lean     # exit 0
lake env lean audits/phase-8/Phase8Attack.lean     # exit 0 (attack Lean truths preserved; Python exploits blocked in Python tests)
& "C:\Users\bryan\anaconda3\python.exe" -m unittest python/test_solve_and_emit.py  # 0 skips
git diff a051b0e..HEAD -- RobustFormulation/SlabCore.lean RobustFormulation/Certificates.lean RobustFormulation/Checker.lean RobustFormulation/Types.lean data audits  # MUST BE EMPTY
```

- Confirm **all 30 frozen Phase 1–7 rationals** AND **all 12 historical `500 µg` Phase 8 rationals** are unchanged, **all 6 witness files** regenerate byte-identically (`Witnesses`..`Phase7Witnesses` completely untouched; `Phase8Witnesses` regenerated via `--emit-phase8`), `STATE.md` is `< 60` lines, `DECISIONS.md` is updated, commit cleanly on **local `main`** (do **not** push), and hand back to Gemini for final Phase 8 closeout audit.
