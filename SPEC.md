# Specification: Robust Food Formulation Under Ingredient Variability

- **Target Benchmark:** USDA FSIS Cooked Sausage (`9 CFR 319.180`, `9 CFR 318.22(b)`, `9 CFR 424.21(c)`) under supplier COA box uncertainty $A \in [\underline{A}, \overline{A}]$ and smokehouse cook yield $Y \in [\underline{Y}, \overline{Y}]$.
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4 only; no Mathlib).

---

## 1. Decision Variables, Roles, Validity & Yield Mapping

For raw ingredient blend vector $x \in \mathbb{Q}^n$:
- Non-negativity & unit raw batch mass: $x_j \ge 0$, $\sum_{j=1}^n x_j = 1$.
- Each ingredient $j$ carries an `IngredientRole` (`skeletalMeat | poultryMeat | waterIce | binderSPI | salt | seasoning`), a `ProteinGroup` (`group1 | group2 | none` per `9 CFR 318.22`), a non-negative `costPerKg`, and COA uncertainty intervals in $[0, 1]$ for fat $f_j \in [\underline{f}_j, \overline{f}_j]$, moisture $w_j \in [\underline{w}_j, \overline{w}_j]$, protein $p_j \in [\underline{p}_j, \overline{p}_j]$, and salt $s_j \in [\underline{s}_j, \overline{s}_j]$.
- **Metadata & Schema Validity (`invalid` if violated):**
  - Every COA interval satisfies $0 \le \text{lo} \le \text{hi} \le 1$; `cookYield` satisfies $0 < \underline{Y} \le \overline{Y} \le 1$; all `FSISLimits` fractions lie in $[0, 1]$ with `minSalt ≤ maxSalt`.
  - Role-to-protein-group consistency (`RT-01` / `9 CFR 318.22(a)(2)–(3)`):
    - `skeletalMeat` $\implies$ `group1`; `poultryMeat` $\implies$ `group1`
    - `binderSPI` $\implies$ `group2`
    - `waterIce` or `salt` $\implies$ `none` with `protein.lo = 0 ∧ protein.hi = 0`
    - `seasoning` $\implies$ `group2` or (`none` with `protein.lo = 0 ∧ protein.hi = 0`)
  - Duplicate ingredient IDs (`RT-02`): distinct blend lines sharing the same `name` must agree on `role`, `proteinGroup`, COA intervals, and `costPerKg` (conflicting metadata $\implies$ `invalid`; consistent split lots are permitted and aggregated linearly).
- Let raw totals be $F_{\text{raw}} = \sum f_j x_j$, $W_{\text{raw}} = \sum w_j x_j$, $P_{\text{raw}} = \sum p_j x_j$, $P_{1,\text{raw}} = \sum_{j \in \text{group1}} p_j x_j$, $P_{2,\text{raw}} = \sum_{j \in \text{group2}} p_j x_j$, and $S_{\text{raw}} = \sum s_j x_j$.
- **Smokehouse Cook Yield ($Y \in [\underline{Y}, \overline{Y}]$, default $[0.88, 0.92]$):** Under moisture-only cook shrink ($\Delta W_{\text{cook}} = 1 - Y$), finished-product fractions are:
  $$F_{\text{fin}} = \frac{F_{\text{raw}}}{Y},\quad W_{\text{fin}} = \frac{W_{\text{raw}} - (1 - Y)}{Y},\quad P_{\text{fin}} = \frac{P_{\text{raw}}}{Y},\quad P_{2,\text{fin}} = \frac{P_{2,\text{raw}}}{Y},\quad S_{\text{fin}} = \frac{S_{\text{raw}}}{Y}.$$

---

## 2. Regulatory, Physical & House Constraints (Hardened)

Source check (2026-12-14, eCFR Title 9 current to 2026-12-10): constraints 2, 3, 4, 5 are regulatory; constraints 1 and 6 are **house product specs**, not regulation; constraint 7 is **physical cook-shrink feasibility**. See `DECISIONS.md`.

1. **Skeletal Meat Identity Floor (house spec):** `9 CFR 319.180(a)` requires the product to be prepared from raw skeletal muscle meat (or raw skeletal muscle meat and raw/cooked poultry meat) but sets no numeric meat minimum; the 0.65 floor is a design choice encoding that identity requirement.
   $$\sum_{j \in \text{skeletalMeat}} x_j \ge 0.65 \quad (\text{raw batch basis})$$
2. **Poultry Meat Cap (`9 CFR 319.180(a)`, "not in excess of 15 percent of the total ingredients, excluding water"):**
   $$\sum_{j \in \text{poultryMeat}} x_j \le 0.15\left(1 - \sum_{j \in \text{waterIce}} x_j\right)$$
3. **Isolated Soy Protein (SPI) Cap (`9 CFR 424.21(c)`, binders table: isolated soy protein, sausage as provided for in Part 319, "2 percent"):** The table does not state the basis (formulation vs. finished product); capping raw SPI at $0.02\,\underline{Y}$ satisfies both readings when $0 < \underline{Y} \le \overline{Y} \le 1$.
   $$\sum_{j \in \text{binderSPI}} x_j \le 0.02\,\underline{Y}$$
4. **Finished Fat Ceiling (`9 CFR 319.180(a)`, not more than 30 percent fat):**
   $$F_{\text{raw}} \le 0.30\,\underline{Y}$$
5. **Finished Fat + Added Water Ceiling (`9 CFR 319.180(a)`, no more than 40 percent fat + added water; added water per `9 CFR 318.22(b)`, footnote: AW = TW − (TP − (P − 1.0))·4):** The $\max(0, \cdot)$ is our interpretation for $P_2 < 1\%$; it gives a smaller indigenous-water credit than the literal formula, so it is conservative.
   With $\text{AW} = W_{\text{fin}} - 4\big(P_{\text{fin}} - \max(0, P_{2,\text{fin}} - 0.01)\big)$, clearing $Y > 0$ yields two exact linear inequalities (both tightest at highest yield $\overline{Y}$, and both required simultaneously so compliance holds regardless of which $\max$ branch is active):
   - **Branch 1 ($P_{2,\text{fin}} \le 0.01$):** $F_{\text{raw}} + W_{\text{raw}} - 4 P_{\text{raw}} \le 1 - 0.60\,\overline{Y}$
   - **Branch 2 ($P_{2,\text{fin}} \ge 0.01$):** $F_{\text{raw}} + W_{\text{raw}} - 4 P_{1,\text{raw}} \le 1 - 0.56\,\overline{Y}$
6. **Finished Protein Floor, Salt Band & Seasoning Target (house product spec, not regulatory):**
   - Protein floor: $P_{\text{raw}} \ge 0.12\,\overline{Y}$
   - Salt band: $0.018\,\overline{Y} \le S_{\text{raw}} \le 0.022\,\underline{Y}$
   - Seasoning/cure target: $\sum_{j \in \text{seasoning}} x_j = 0.015$
7. **Non-Negative Finished Water (`RT-04`, moisture-only shrink physical feasibility):**
   Cook shrink $1 - Y$ cannot exceed raw moisture $W_{\text{raw}}$ anywhere in the COA box or yield interval (`W_fin ≥ 0`):
   $$1 - Y \le W_{\text{raw}} \quad \text{across } [\underline{W}, \overline{W}] \times [\underline{Y}, \overline{Y}].$$

---

## 3. Core Theorems & API Separation (Phase 2 & Phase 3)

1. **`BoxRobust`:** $\forall x \ge 0,\; \forall A \in [\underline{A}, \overline{A}],\; \forall Y \in [\underline{Y}, \overline{Y}]$, worst-case endpoint compliance (including `0 < Y_lo ≤ Y_hi ≤ 1`, shrink coverage $1 - Y \le W_{\text{raw}}$, poultry cap, and both `9 CFR 318.22(b)` branches) implies finished-product compliance `Compliant` for every realization in the COA box and yield interval.
2. **`WeakDuality`:** For primal-feasible $x \ge 0$ ($A x \ge b$) and dual-feasible $y \ge 0$ ($A^T y \le c$), $b^T y \le c^T x$, certifying $\epsilon$-optimality when $c^T x - b^T y \le \epsilon$ (with `epsilon = 0` required for Phase 3 exact Price-of-Robustness reporting).
3. **`Farkas` (Equality & Inequality Forms):** Both $y^T M \ge 0 \land y^T b < 0 \implies \neg\exists x \ge 0, Mx = b$ and $y \ge 0 \land y^T A \le 0 \land y^T b > 0 \implies \neg\exists x \ge 0, Ax \ge b$, with explicit list-length checks at the checker boundary.
4. **`Checker` Soundness & Frozen Benchmark Binding:**
   - Generic checkers (`checkRobust lim b`, `evaluate lim b`) plus **frozen benchmark wrappers** (`checkFrozenFSISBenchmark b`, `evaluateFrozenFSISBenchmark b`) fixed to `defaultFSISLimits` so altered caller limits can never impersonate the frozen benchmark.
   - Phase 3 canonical LP builder `buildRobustLP lim ings` with a proved bridge theorem linking feasible LP vectors to `RobustEndpoints` (and `farkasIneq` rays to global infeasibility over `ings`).

---

## 4. Four-Valued Verdict Contract & Phase 3 Test Cases

Every evaluation returns `verified | infeasible | indeterminate | invalid`:
- **`verified`**: All admissible realizations in the COA box and yield interval satisfy every constraint.
- **`infeasible`**: Verified Farkas certificate proves no non-negative blend satisfies the canonical robust LP for the given `lim` and `ings`.
- **`indeterminate`**: Valid inputs whose uncertainty box violates or spans a compliance or physical shrink-coverage boundary (`W_raw < 1 - Y`), or optimality gap exceeds $\epsilon$.
- **`invalid`**: Malformed COA/yield intervals, negative/out-of-range limits, negative costs, role/proteinGroup contradictions, or conflicting duplicate ingredient names.

**Phase 3 Required Regression Witnesses (`Witnesses.lean`):**
- **Case A (Passing Robust Witness):** Model-compliant meat sausage passing all formalized §1–§2 constraints across full COA box & yield $[0.88, 0.92]$, reporting exact `ε = 0` raw-mix Price of Robustness (\$/kg raw batch, baseline `Y = 0.90`; excludes §5 out-of-scope items such as curing agents, phosphates, and labeling).
- **Case B (Nominal-Passes / Robust-Fails Counterexample):** Nominal blend looks legal, rejected by Lean with an explicit mass-consistent adversarial COA/yield realization (plus isolated yield-only and COA-only failure lemmas).
- **Case C (Farkas Robustly Infeasible Witness):** Artificial widened independent-box stress test (not a physical supplier claim) triggers a verified `farkasIneq` ray tied via `buildRobustLP` to the declared widened delta from `ings` (paired with a conditional feasible control when residual mass is bounded).
- **Case D (Regulatory Loophole Regression Test):** Meatless soy–water slurry (`0% beef, 0% pork, 76.8% water, 20% SPI, 1.7% salt, 1.5% seasoning`, explicitly identity-bound to `caseDWeights`) must be **rejected** independently by the house skeletal-meat floor, `9 CFR 424.21(c)` 2% SPI cap, and `9 CFR 318.22(b)` Group 2 added-water formula.

---

## 5. Trusted Computing Base (TCB)

| Layer | Axiomatized / Assumed | Mechanically Proved in Lean 4 |
| --- | --- | --- |
| Regulatory spec | `9 CFR 319.180(a)` fat, fat+AW, and 15% poultry limits; `318.22(b)` AW formula; `424.21(c)` 2% SPI cap; house specs ($0.65$ meat floor, protein, salt, seasoning) | Universal satisfaction across all $A \in [\underline{A}, \overline{A}]$ and $Y \in [\underline{Y}, \overline{Y}]$; frozen benchmark fixed to `defaultFSISLimits` |
| Cook physics | Moisture-only smokehouse cook shrink ($\Delta W_{\text{cook}} = 1 - Y$) with zero fat/protein/salt drip loss | Exact linear yield reduction, two-branch `max` soundness, and $W_{\text{fin}} \ge 0$ shrink coverage |
| Physical inputs | Supplier COA intervals $[\underline{A}_{ij}, \overline{A}_{ij}]$, ingredient master mapping (`name` $\to$ species/`IngredientRole`/`ProteinGroup`; free-text names are untrusted), batch homogeneity | `[0,1]` domain checks, role-group consistency, duplicate-ID consistency, interval soundness, duality, Farkas |
| Solver | External LP solver (SciPy/HiGHS) produces candidate $(x^*, y^*)$ | Checker rejects floating-point drift, mismatched vector lengths, blends violating formalized §1–§2 constraints, unbound nominal baselines, or invalid certificates |
| Out of scope (v1) | Curing-agent/nitrite and phosphate compliance (`9 CFR 319.180(a)`), laboratory analytical determinations (`9 CFR 318.22(b)`), allergen/finished-product labeling (`21 CFR`/`9 CFR 317`), microbial lethality, and plant product-release signoff | Explicitly excluded; proofs apply only to the stated mathematical model |

---

## 6. Roadmap

- **Phase 1 (Complete):** Repo skeleton, hardened `SPEC.md`, COA CSV with roles/protein groups, compiling starter Lean 4 types/checker.
- **Phase 2 (Complete + Closed):** Core theorems proved (`435939c`); adversarial audit remediated (`5367e25`, `47f10e3`, `6788309`).
- **Phase 3 (Complete + Closed):** Python `Decimal`-validated HiGHS solver $\to$ `Witnesses.lean` Cases A–D, canonical LP bridge, cross-SciPy determinism (`ad62966`).
- **Phase 4 (Complete + Closed at `1a49667`):** Physical mass conservation $f_j + w_j + p_j + s_j \le 1$ via exact Lagrangian duality ($\lambda \in \{0, 1\}$) in additive modules (`CoupledSimplex.lean`, `Phase4Witnesses.lean`, `Phase4Regressions.lean`).
- **Phase 5 (Complete + Closed at `7c23dd5`):** Two-layer additive expansion separating category-agnostic mathematics (`SlabCore.lean`) from USDA FSIS sausage adapters (`ResidualSlab.lean`, `OperationalMargins.lean`, `Phase5Witnesses.lean`, `Phase5Regressions.lean`).
- **Phase 6 (Active — Multi-Category Proof: FDA Dairy Standardization under `21 CFR 131.110` on Untouched `SlabCore.lean`):** Three-component equality-slab milk standardization (`fat + msnf + water = 1`) and Coriolis silo metering in additive modules (`DairyStandardization.lean`, `Phase6Witnesses.lean`, `Phase6Regressions.lean`) with zero edits to `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, or any Phase 1–5 sausage module.

---

## 7. Phase 4: Coupled Mass-Closure Uncertainty ($f + w + p + s \le 1$)

All v1 modules (`BoxRobust.lean`, `RobustLP.lean`, `Witnesses.lean`) remain frozen and unmodified. Phase 4 adds physical mass closure per ingredient:

1. **Coupled Realization & Non-Emptiness Guard:**
   - `Comp.InCoupledBox c ing := c.InBox ing ∧ c.fat + c.moisture + c.protein + c.salt ≤ 1`, lifted to `RealizesCoupled b r`.
   - `checkCoupledLineValid` adds the non-emptiness guard `ing.fat.lo + ing.moisture.lo + ing.protein.lo + ing.salt.lo ≤ 1` (guarantees every valid ingredient has at least the point `(fat.lo, moisture.lo, protein.lo, salt.lo)` in its coupled box).
2. **Exact Lagrangian-Dual Upper Bound (`coupledUpper`):**
   - For any `k : LinCoeff` and `c.InCoupledBox ing`: for any multiplier $\lambda \ge 0$, `k.eval c ≤ λ + (k - λ·1).upper ing`.
   - For all Phase 4 functionals ($k_i \in \{-4, 0, 1\}$), $\lambda \in \{0, 1\}$ attains the exact supremum over the coupled box:
     $$\text{coupledUpper}(k, \text{ing}) := \min\!\big(\text{upper}(k, \text{ing}),\; 1 + \text{upper}(k - \mathbf{1}, \text{ing})\big).$$
   - Lower-bound rows (`protein`, `saltLo`, `shrink`) are unchanged because $k_i \ge 0$ attains its minimum at the independent lower corner `lo` (already valid whenever $\sum \text{lo} \le 1$).
3. **Canonical Coupled LP, Soundness & Price of Robustness:**
   - `coupledRobust`: `CoupledEndpoints lim b` (using `coupledUpper` on `fat`, `branch1`, `branch2`, `saltHi`) implies `Compliant lim b r Y` for every `RealizesCoupled b r` and `Y ∈ [Y_lo, Y_hi]`.
   - `buildCoupledRobustLP lim ings`: canonical 22-row LP with bidirectional bridge theorems (`coupledRobustLP_feasible_endpoints`, `coupledRobustLP_of_endpoints`, `coupledRobustLP_farkas_sound`), `checkCoupledRobustOptimal`, `evaluateCoupled`, `evaluateCoupledWithFarkas`, and `checkCoupledPriceOfRobustness` (which additionally requires every nominal composition in `noms` to satisfy `f + w + p + s ≤ 1`).
4. **Target Verified Phase 4 Benchmark Numbers (from `data/sausage_ingredients.csv`, `Y ∈ [0.88, 0.92]`, nominal `Y = 0.90`):**
   - **Coupled robust optimum:** `2319860921/650000000` (`$3.569017/kg` raw batch)
   - **Coupled Price of Robustness (`ε = 0`):** `24513357/50000000` (`$0.490267/kg` raw batch, `+15.92%`)
   - **Box over-conservatism eliminated:** `1719064309/10504000000` (`$0.163658/kg` raw batch, `25.03%` of the v1 box premium)
   - **Strict separation:** Coupled-optimal blend is `.verified` under `evaluateCoupled` while `.indeterminate` under v1 `evaluate` (failing Row 13 only via unphysical `>100%` meat corners).

---

## 8. Phase 5: Two-Sided Residual Closure, Operational Margins & Weighing Robustness

All v1 and closed Phase 4 modules (`CoupledSimplex.lean`, `Phase4Witnesses.lean`, `Phase4Regressions.lean`) and `data/sausage_ingredients.csv` remain frozen and unmodified. Phase 5 resolves `P4-04` and `P4-05`, eliminates the `P4-06` generic tightness gap, and certifies plant-discretized recipes (`P4-02`) behind a clean **two-layer boundary** so future food categories (dairy, plant-based, nutrition) reuse the core mathematics without sausage lock-in.

1. **Category-Agnostic Math Core (`SlabCore.lean`, zero `FSISLimits` imports):**
   - **`BoxSlab` & Constructive Non-Emptiness:** General component-interval vector `lo_i ≤ hi_i` constrained by two-sided sum closure `sumLo ≤ ∑ c_i ≤ sumHi`, checked by `lo ≤ hi ∧ sumLo ≤ sumHi ∧ ∑ lo ≤ sumHi ∧ ∑ hi ≥ sumLo` with a constructive `exists_inSlab` witness.
   - **Universal Exact Signed Lagrangian Dual (`slabUpper`, `slabLower`):**
     $$\text{slabUpper}(k, \text{slab}) := \min_{\lambda \in \{0\} \cup \{k_i\}} \Big((\text{if } \lambda \ge 0 \text{ then } \lambda \cdot \text{sumHi} \text{ else } \lambda \cdot \text{sumLo}) + \text{boxUpper}(k - \lambda \mathbf{1}, \text{slab})\Big),$$
     with `slabLower k slab := -slabUpper (-k) slab`. Proved universally sound (`eval_le_slabUpper`, `slabLower_le_eval`) for *arbitrary* `k`, eliminating the Phase 4 `λ ∈ {0, 1}` restriction (`P4-06` `2s` evaluates directly to exact `9/5`).
   - **Linearized Ratio-Clearing for Scale Errors (`MassBox`):** For raw batch weighings $m_j \in [\underline{m}_j, \overline{m}_j]$ with $\underline{m}_j \ge 0$ and $\sum \underline{m}_j > 0$, any linear ratio inequality $\sum a_j (m_j / \sum m_k) \le \text{rhs}$ (or $\ge \text{rhs}$) clears the positive denominator $\sum m_k$ and reduces soundly to $\sum_j \text{upper}(a_j - \text{rhs}, [\underline{m}_j, \overline{m}_j]) \le 0$ (`massBox_ratio_le`, `massBox_ratio_ge`). Symmetric scale-error corollary (`symMassBox_ratio_le`, `symMassBox_ratio_ge`): for $m_j \in [x_j - \tau_j, x_j + \tau_j]$ with $x_j \ge \tau_j$, $\sum x_j = 1$, and $\sum \tau_j < 1$, shifting $\text{rhs}$ by $\sum |a_j - \text{rhs}| \tau_j$ guarantees compliance across all admissible scale perturbations.

2. **FSIS Two-Sided Residual Adapter (`ResidualSlab.lean`, `data/sausage_ingredients_p5.csv`):**
   - `SlabIngredientBox` pairs each `IngredientBox` with a non-measured residual interval $r_j \in [\underline{r}_j, \overline{r}_j]$ (ash, carbohydrates, spice/cure carriers; Phase 4 corresponds to $[0, 1]$), inducing `sumLo = 1 - r.hi`, `sumHi = 1 - r.lo`.
   - `RealizesSlab`, `SlabCompliant`, `SlabEndpoints`, `slabRobust`, 22-row `buildSlabRobustLP` (using `slabUpper` on rows 8–13, 18–19 and `slabLower` on rows 14–17, 20–21), bidirectional bridges, frozen wrappers (`checkFrozenSlabBenchmark`, `evaluateFrozenSlabBenchmark`), `evaluateSlabWithFarkas` (with `xs.length != ings.length → .invalid` length guard + `_length_mismatch` theorem), and `checkSlabPriceOfRobustness` / `checkDesignatedSlabPoR`.

3. **Operational Safety Margins & Plant Scale Weighing (`OperationalMargins.lean`):**
   - **`MarginSpec` (`defaultMargins`):** Additive guardbands applied via `tightenLimits lim margins`: `fatMargin = 25/10000` (`≤ 29.75%`), `fawMargin = 25/10000` (`≤ 39.75%`), `proteinMargin = 25/10000` (`≥ 12.25%`), `saltLoMargin = 0`, `saltHiMargin = 0`, `yieldLoMargin = 5/1000` (`0.875`), `yieldHiMargin = 5/1000` (`0.925`), with monotonicity `tightenLimits_monotone : SlabCompliant (tightenLimits lim m) b → SlabCompliant lim b`.
   - **`ScaleSpec` (`defaultScale`):** `batchMassKg = 100`, fractional weighing tolerances `taus = [5/10000, 5/10000, 5/10000, 1/10000, 1/10000, 1/10000]` (`±50 g` on majors, `±10 g` on minors for a `100 kg` batch), and `seasoningBand = 5/10000` (`[1.45%, 1.55%]` realized seasoning around a **fixed** `1.5%` batch target so cure under-dosing is never used as a slack trick).
   - **24-Row Scale-Robust LP (`buildScaleSlabLP`):** Keeps target rows `0–1` (`∑ x = 1`) and `4–5` (`seasoning = 0.015`) unshifted, shifts rows `2–3`, `6–21` by $\sum |a_j - \text{rhs}| \tau_j$, and enforces realized seasoning band `[target - band, target + band]` with scale shifts on rows `22–23`, backed by `scaleSlabLP_feasible_sound` and a direct discretized-batch verifier (`checkPlantBatch`, `evaluatePlantBatch`) checking `0.1 kg`-rounded `100 kg` batch sheets over `MassBox`.

4. **Target Verified Phase 5 Benchmark Numbers (from `data/sausage_ingredients_p5.csv`, USD/kg raw batch, `ε = 0`):**
   - **Phase 5a Two-Sided Slab Optimum (`defaultFSISLimits`):** `230823137157/64675000000` (`$3.568970/kg`; opens Branch 2 slack, fails Phase 4 Row 13 by `-0.000161` for strict separation).
   - **Case C Rescue (`Witnesses.widened` + Phase 5 residual bounds):** **Feasible** and `.verified` at `15195533967/3184000000` (`$4.772467/kg`), because $f + w + p \ge 0.988$ raises minimum beef protein from `8%` to `12.8%`.
   - **Case C5 True Slab Infeasibility:** Mass-consistent widening of `Witnesses.widened` (`beef` `moisture.hi` widened `0.64 → 0.72` alongside the `0.08` protein drop) remains **Farkas-infeasible** under Phase 5a (`b·y > 0`).
   - **Phase 5b-1 Scale-Tolerance Continuous Optimum (`defaultFSISLimits` + `defaultScale`):** `144772158772843/40421875000000` (`$3.581530/kg`).
   - **Phase 5b-1 `0.1 kg`-Grid `100 kg` Plant Batch:** `[40.9, 32.6, 21.7, 1.7, 1.6, 1.5]` kg = `359947/100000` (`$3.599470/kg`).
   - **Phase 5b-2 Guardbanded + Scale-Tolerance Continuous Optimum (`defaultMargins` + `defaultScale`):** `192181516224677/51740000000000` (`$3.714370/kg`).
   - **Phase 5b-2 `0.1 kg`-Grid `100 kg` Guardbanded Plant Batch:** `[43.8, 30.7, 20.7, 1.7, 1.6, 1.5]` kg = `372977/100000` (`$3.729770/kg`, still below v1 box `$3.732675/kg` despite full guardbands, `[0.875, 0.925]` yield, scale tolerances, and `0.1 kg` discretization).

5. **Out-of-Scope Boundary:** Non-moisture fat/protein drip loss (bilinear), cure/nitrite/phosphate statutory limits, microbial lethality, and commercial plant release remain outside the trusted computing base.


---

## 9. Phase 6: FDA Dairy Standardization (`21 CFR 131.110`) on Untouched `SlabCore.lean`

Phase 6 proves multi-category generality: `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, and all Phase 1–5 sausage modules and CSVs remain frozen and unmodified. `DairyStandardization.lean` imports **only** `SlabCore` and `Checker` (zero references to `FSISLimits`, `IngredientBox`, `BoxRobust`, `CoupledSimplex`, `ResidualSlab`, or `OperationalMargins`).

1. **Three-Component Equality Slab (`SlabBox 3`, `sumLo = 1, sumHi = 1`):**
   - Each milk/dairy stream in `data/dairy_streams.csv` carries `DairyRole` (`rawMilk | skimMilk | cream | condensedSkim | dryWholeMilk | nfdm | addedWater`), COA intervals for milkfat $f_j \in [\underline{f}_j, \overline{f}_j]$, milk solids not fat $\text{msnf}_j \in [\underline{m}_j, \overline{m}_j]$, and water $w_j \in [\underline{w}_j, \overline{w}_j]$, and exact physical mass conservation $f_j + m_j + w_j = 1$.
   - Validity (`checkDairyLimitsValid`, `checkDairyLineValid`, `checkDairyDuplicatesConsistent`, `checkDairyBlendValid`) lifts via `SlabCore.exists_inSlab` to non-emptiness (`checkDairyBlendValid_nonempty`), while upper/lower component bounds delegate directly to `SlabCore.slabUpper 3` and `SlabCore.slabLower 3`.

2. **Modeled Baseline Limits (`defaultDairyLimits` — Regulatory vs. House Specs):**
   - **Statutory composition (`21 CFR 131.110(a)`):** Milk in final package form contains not less than `3.25%` milkfat (`13/400`), not less than `8.25%` milk solids not fat (`33/400`), and permits standardization only by separating milkfat or adding cream, concentrated milk, dry whole milk, skim milk, concentrated/condensed skim milk, or nonfat dry milk (`addedWater = 0`).
   - **House product & process specs (not CFR):** Milkfat giveaway ceiling `≤ 3.75%` (`3/80`), total milk solids ($f + m$) band `[12.00%, 12.90%]` (`[3/25, 129/1000]`), whole-milk base floor `rawMilk ≥ 50%` (`1/2`), and powder dispersion ceiling `nfdm ≤ 3%` (`3/100`).
   - **Explicit Exclusions (outside TCB):** Pasteurization / ultrapasteurization (`21 CFR 131.110(a)` / PMO), optional vitamin A/D carriers (`131.110(b)`), optional characterizing flavorings (`131.110(c)`), AOAC methods of analysis (`131.110(d)`), and labeling (`131.110(e)`).

3. **Canonical 10-Row Dairy LPs & Coriolis Metering (`buildDairySlabLP`, `buildDairyBoxLP`, `buildDairyScaleLP`):**
   - **Rows `0–1`:** $\sum x_j = 1$ (unshifted); **Row `2`:** `-roleSum .addedWater ≥ 0` (enforces `addedWater = 0`; shifted like rows `3–9` in the scale LP); **Row `3`:** `rawMilk ≥ minRawMilk`; **Row `4`:** `nfdm ≤ maxNFDM`; **Rows `5–6`:** `fat ∈ [minFat, maxFat]`; **Row `7`:** `msnf ≥ minMSNF`; **Rows `8–9`:** `fat + msnf ∈ [minTS, maxTS]` (couples `fat` and `msnf` through `water = 1 - fat - msnf`).
   - **Coriolis Silo Metering (`defaultDairyScale`):** `batchMassKg = 10000`, `taus = [1/1000, 1/1000, 2/10000, 2/10000, 0]` (`±10 kg` raw milk/skim, `±2 kg` cream/condensed skim, `0 kg` closed unused NFDM chute). Rows `0–1` stay unshifted and rows `2–9` shift by $\sum |a_{ij} - \text{rhs}_i| \tau_j$ via `SlabCore.symMassBox_ratio_ge` (row `2` shift is `0` on `dairy_streams.csv`, which has no `addedWater` stream, and `1/10000` when an `addedWater` stream has `τ = 1/10000`); verified designated silo sheet wrappers (`checkOnGrid 1`, `checkDesignatedDairyBatch`, `evaluateDesignatedDairyBatch`) bind `10,000 kg`, ordered `defaultDairyScale`, `5` streams, and `1 kg` batch increments.
   - **Gate-3 Parity Built In:** Exact 3-part nominal closure (`fat_nom + msnf_nom + water_nom = 1`) in `validate_dairy_csv`, full Lean/Python input validation parity (`dairy_limits_valid`, `dairy_line_valid`, `dairy_duplicates_consistent`, `dairy_scale_valid`, `dairy_batch_inputs_valid`), and length-guarded `evaluateDairyWithFarkas`.

4. **Verified Target Phase 6 Benchmark Numbers (`data/dairy_streams.csv`, USD/kg Batch, `ε = 0`):**
   - **Dairy Nominal Optimum:** `115159/254450` (`$0.452580/kg`)
   - **Dairy Independent-Box Optimum:** `36637127/75256000` (`$0.486833/kg`; Box PoR `13118225223/382977784000` = `+$0.034253/kg`)
   - **Dairy Equality-Slab Optimum (`SlabBox 3`):** `7153/15300` (`$0.467516/kg`; Slab PoR `1162963/77861700` = `+$0.014936/kg`)
   - **Box Over-Conservatism Eliminated:** `222418751/11514168000` (`$0.019317/kg`, `56.39%` of box PoR). Slab optimum is `.verified` under `evaluateFrozenDairyBenchmark` and `.indeterminate` under independent box, failing Row `8` (`minTS`) only by `≈ -0.002913`.
   - **Tight-TS Feasibility Separation (`maxTS = 12.80%`):** Independent box is **infeasible** (Farkas ray) while equality slab remains `.verified` at `7153/15300`.
   - **Coriolis Metering Continuous Optimum (`defaultDairyScale`):** `2749464859/5868500000` (`$0.468512/kg`; `x_j ≥ τ_j` holds on all 5 streams).
   - **Executable `1 kg`-Grid `10,000 kg` Silo Batch Sheet:** `[9387, 582, 5, 26, 0]` kg = `58567/125000` (`$0.468536/kg`), `.verified` under `evaluateDesignatedDairyBatch`.
   - **Case B (Nominal-Passes / Robust-Fails):** Nominal optimum drops to `1847203/61068000` (`≈ 3.0248% < 3.25%` milkfat) on a mass-closed seasonal lot.
   - **Case C (Farkas Infeasibility):** Restricting to `[raw_milk, raw_skim, cream_40]` with `minMSNF = 9.00%` is `.infeasible` with a kernel-checked Farkas ray.
   - **Case D (`21 CFR 131.110(a)` Added-Water Adulteration):** `[0, 0, 8.5%, 0, 8.8%, 82.7%]` (`cream_40` + `nfdm` + `added_water`) satisfies compositional rows `5–9` and is rejected independently by rows `2` (`addedWater = 0`), `3` (`rawMilk ≥ 50%`), and `4` (`nfdm ≤ 3%`).

---

## 10. Phase 7: FDA CPG Nutrition Labeling (`21 CFR 101.9`, `101.54`, `101.61`) on Untouched `SlabCore.lean`

Phase 7 extends multi-category generality to FDA Consumer Packaged Goods (CPG) nutrition labeling (`Choice 7A + C2`): `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, and all Phase 1–6 meat and dairy modules, datasets, and audits remain frozen and unmodified. `CpgLabeling.lean` imports **only** `SlabCore` and `Checker` (zero references to meat or dairy types).

1. **Seven-Coordinate Disjoint Macronutrient Slab (`SlabBox 7`) + Residual Ash + Sodium (`data/cpg_bar_ingredients.csv`):**
   - Each cold-pressed grain-bar ingredient carries a typed `CpgRole` (`grainBase | solubleFiber | insolubleFiber | cocoaFlavor | nutSeed | binderSyrup | salt`), 7 disjoint mass-fraction COA intervals (`unsatFat`, `satFat`, `protein`, `availCarb`, `solFiber`, `insolFiber`, `moisture`), a non-measured residual-ash interval (`sumLo = 1 - residual.hi`, `sumHi = 1 - residual.lo`), and a separate sodium interval bounded cleanly inside ash (`0 ≤ sodium.lo ≤ sodium.hi ≤ residual.lo`), guaranteeing physical mass conservation $\sum_{i=0}^{6} c_i + \text{na} \le 1$ on every admissible lot.
   - Linear functionals (per g of `40 g` bar, cold-pressed $Y = 1$): `totalFat = [1,1,0,0,0,0,0]`, `satFat = [0,1,0,0,0,0,0]`, `protein = [0,0,1,0,0,0,0]`, `dietaryFiber = [0,0,0,0,1,1,0]`, `moisture = [0,0,0,0,0,0,1]`, and fiber-adjusted Atwater calories (`21 CFR 101.9(c)(1)(i)(C)`) `calories = [9,9,4,4,2,0,0]` (`2 kcal/g` soluble non-digestible fiber, `0 kcal/g` insoluble fiber).
   - Upper/lower per-ingredient bounds delegate directly to `SlabCore.slabUpper 7` and `SlabCore.slabLower 7`, lifting via `SlabCore.exists_inSlab` to constructive lot non-emptiness (`checkCpgBlendValid_nonempty`).

2. **Nutrition Facts Rounding Grid (`CpgLabel`) & Regulatory Contract (`defaultCpgLimits`):**
   - **Product & Serving (`21 CFR 101.12` Table 2):** Grain-based bar with `RACC = 40 g`, `1` bar = `1` serving = `40 g`.
   - **Rounding Grid (`checkCpgLabelValid`, `21 CFR 101.9(c)`):** Rejects invalid labels (e.g., `123 kcal`, `2.3 g` fat, `117 mg` sodium). Requires `servingG > 0`, `declCalories` (`0`, or `5..50` mult `5`, or `> 50` mult `10`), `declTotalFat` & `declSatFat` (`0`, or `0.5..5` mult `0.5`, or `> 5` mult `1`, with `declSatFat ≤ declTotalFat`), `declFiber` & `declProtein` (`0`, or `≥ 1` mult `1`), and `declSodiumMg` (`0`, or `5..140` mult `5`, or `> 140` mult `10`).
   - **Default Panel (`defaultCpgLabel`):** `servingG = 40`, `declCalories = 120`, `declTotalFat = 5/2`, `declSatFat = 1`, `declFiber = 6`, `declProtein = 4`, `declSodiumMg = 120`.
   - **Statutory Compliance & Claims:**
     - Class I Dietary Fiber (`21 CFR 101.9(g)(4)(i)`, combined indigenous + added fiber per FDA database guidance): actual `≥ 100%` declared (`≥ 6.0 g/40 g`) AND **"High Fiber"** (`21 CFR 101.54(b)`): `≥ 20%` of `28 g` DRV (`≥ 5.6 g/40 g`).
     - Class II Protein (`21 CFR 101.9(g)(4)(ii)`, indigenous only; no protein claim, so `%DV`/PDCAAS under `101.9(c)(7)` is not triggered): actual `≥ 80%` declared (`≥ 3.2 g/40 g`).
     - `120%` Third-Group Excess Caps (`21 CFR 101.9(g)(5)`): Calories `≤ 144 kcal`, Total Fat `≤ 3.0 g`, Sat Fat `≤ 1.20 g`, Sodium `≤ 144 mg` per `40 g` bar.
     - Disclosure-free Low Fat (`21 CFR 101.54(d)(1)` + `101.62(b)(2)`): Total Fat `≤ 3 g` per `40 g` RACC (avoids mandatory proximate fat disclosure on the fiber claim).
     - **"Low Sodium"** (`21 CFR 101.61(b)(4)`): Sodium `≤ 140 mg` per `40 g` RACC.
     - General Disclosure Ceilings (`21 CFR 101.13(h)(1)`): `totalFat ≤ 13 g`, `satFat ≤ 4 g`, `sodium ≤ 480 mg` proved implied by the tighter ceilings above.
   - **House Specs (not CFR):** `grainBase ≥ 40%`, `insolubleFiber ≤ 8%`, `cocoaFlavor ≥ 5%`, `nutSeed ≥ 2%`, `binderSyrup ≥ 22%`, `salt ∈ [0.5%, 0.7%]`, `moisture ∈ [7%, 16%]`.
   - **Explicit Exclusions (outside TCB):** Supplier COA honesty, 12-unit composite AOAC analytical variance (`101.9(g)(2)`), thermal moisture bake-loss (`Y = 1` cold-pressed only), added vs. intrinsic sugars, cholesterol, trans fat, micronutrients/vitamins, PDCAAS protein claims (`101.9(c)(7)`), allergen labeling, and NIST Handbook 133 net-weight checkweighing.

3. **Canonical 20-Row CPG LPs & 3-Tier `500 kg` Batch Verification (`buildCpgSlabLP`, `buildCpgBoxLP`, `buildCpgScaleLP`):**
   - **Rows `0–1`:** $\sum x_j = 1$ (unshifted); **Rows `2–8`:** role constraints (`grainBase ≥ 40%`, `insolubleFiber ≤ 8%`, `cocoaFlavor ≥ 5%`, `nutSeed ≥ 2%`, `binderSyrup ≥ 22%`, `salt ≥ 0.5%`, `salt ≤ 0.7%`); **Rows `9–19`:** `kcal_120` (9), `fat_120` (10), `fat_low_3g` (11), `sfat_120` (12), `fib_c1` (13), `fib_high` (14), `prot_c2` (15), `na_120` (16), `na_low_140` (17), `mois_min` (18), `mois_max` (19).
   - **500 kg Batch Scale (`defaultCpgScale`):** `batchMassKg = 500`, `taus = [1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/1000, 1/10000]` (`±0.5 kg` bulk bins `0–5`, `±0.05 kg` micro-scale `sea_salt` bin `6`). Rows `0–1` stay unshifted; rows `2–19` shift by $\sum |a_{ij} - \text{rhs}_i|\tau_j$ via `SlabCore.symMassBox_ratio_ge`.
   - **Day-1 Gate-3 Hardening:** All three verification tiers upfront — Generic (`evaluateCpgBatch`), Designated (`evaluateDesignatedCpgBatch` binding `defaultCpgLimits`, `defaultCpgScale`, canonical 7-role order, distinct trimmed names `cpgTrimName`, `0.1 kg` grid `checkCpgOnGrid 10`), and Frozen (`evaluateFrozenCpgBatchSheet` in `Phase7Witnesses.lean` binding `bars7`) — alongside length-guarded `evaluateCpgWithFarkas`, exact `Fraction(parse_decimal(...))` CSV ingestion, immutable Python constants, strict CSV identifier hygiene + lossless `lean_str`, and explicit `0.368 mg/bar` worst-case protein margin disclosure on `batch_sheet_sound`.

4. **Verified Target Phase 7 Benchmark Numbers (`data/cpg_bar_ingredients.csv`, USD/kg Batch, `ε = 0`):**
   - **Nominal Optimum:** `852307/380000` (`$2.242913/kg`)
   - **Independent-Box Optimum:** `8435529/3595000` (`$2.346461/kg`; Box PoR `28291471/273220000` = `+$0.103548/kg`)
   - **`SlabBox 7` Optimum:** `2111917/907200` (`$2.327951/kg`; Slab PoR `36644437/430920000` = `+$0.085038/kg`)
   - **Box Over-Conservatism Eliminated:** `301851469/16306920000` (`$0.018511/kg`, `17.88%` of box PoR; slab opt fails box row `9` `kcal_120` only).
   - **Tight-Calorie Feasibility Separation (`declCalories = 110`):** Independent box is **Farkas-infeasible** while `SlabBox 7` remains `.verified` at `9915709/3546250` (`$2.796111/kg`).
   - **`500 kg` Scale-Robust Continuous Optimum:** `156080833029/65590000000` (`$2.379644/kg`; `x_j ≥ τ_j` holds on all 7 ingredients).
   - **Executable `0.1 kg`-Grid `500 kg` Batch Sheet (`12,500` bars):** `[2903/10, 173/10, 393/10, 289/10, 53/5, 111, 13/5]` kg = `119137/50000` (`$2.382740/kg`), `.verified` under `evaluateFrozenCpgBatchSheet` (`0.368 mg/bar` worst-case protein margin: `800172/250025 g` vs `16/5 g`).
   - **Case B1 (Rounding Trap):** Nominal bar at `[48333/76000, 0, 1019/15200, 1/20, 1/50, 11/50, 7/1000]` (`1689449/760000` = `$2.222959/kg`) hits `28/5 = 5.60 g` High Fiber, which rounds UP to `6 g` (`101.9(c)(6)(i)`) and immediately violates Class I `101.9(g)(4)(i)` (`≥ 6.0 g`) even at nominal.
   - **Case B2 (Adverse COA Lot):** Under a mass-closed adverse COA lot, nominal optimum drops to `382949/76000` (`5.0388 g/bar < 5.6 g` High Fiber & `< 6.0 g` Class I) while slab optimum holds at exact `6 g/bar`.
   - **Case C (`declCalories = 100`):** Certified `.infeasible` via `SlabBox 7` Farkas ray.
   - **Case D (Claim / Disclosure Rejections):** High-fat + high-salt `[50/100, 6/100, 8/100, 5/100, 8/100, 22/100, 1/100]` fails rows `[8, 10, 11, 16, 17]`; disclosure-only high-fat `[503/1000, 60/1000, 80/1000, 50/1000, 80/1000, 220/1000, 7/1000]` fails rows `[10, 11]`.

---

## 11. Phase 8: Biosecurity Supply-Shock Ration & Mycotoxin Defense (Option 8A) on Untouched `SlabCore.lean`

Phase 8 extends the multi-domain proof architecture to **food defense, emergency nutritional adequacy under agricultural supply shock, and two-layer mycotoxin control** (`Option 8A`): `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, and all Phase 1–7 meat, dairy, and CPG Lean modules, datasets, and audits remain frozen and unmodified. `RobustFormulation/BiosecurityRation.lean` imports **only** `SlabCore` and `Checker` (zero references to meat, dairy, or CPG types).

1. **Five-Coordinate Proximate Slab (`SlabBox 5`) + Trace Biosecurity Attributes (`data/biosecurity_ration_stocks.csv`):**
   - Each emergency depot commodity carries a typed `BioRole` (`cerealWheat | cerealMaize | legumePulse | oilFortified | sugarStaple | premixFortif | resilientProtein`), five disjoint mass-fraction COA intervals (`fat`, `protein`, `availCarb`, `fiber`, `moisture`), a non-measured residual-ash interval (`sumLo = 1 - residual.hi`, `sumHi = 1 - residual.lo`), and four separated trace biosecurity/nutrient intervals: limiting essential amino acid **lysine** (`g/kg`), **vitamin A** (`µg RAE/kg`), **total aflatoxins** (`ppb = µg/kg`), and **deoxynivalenol / DON** (`ppb = µg/kg`), plus `costPerKg` (`USD/kg`).
   - Physical containment invariant (`checkBioCommodityValid`): `lysine.hi ≤ 1000 * protein.lo`, proving `bioLysine_le_protein` (every admissible lot satisfies `lysine_g / 1000 ≤ protein`). Trace micronutrients/mycotoxins (`µg/kg = 10⁻⁹ kg/kg`, total mass `< 0.03%`) sit outside the normalized macronutrient slab.
   - Linear functionals (`per kg` of commodity): `kcal = [9000, 4000, 4000, 0, 0]` (conservative `0 kcal/g` on dry-staple fiber), `protShare = [-9, 36, -4, 0, 0]` (clearing `4·prot ≥ 0.10·kcal`), `fatShare = [747, -68, -68, 0, 0]` (clearing `9·fat ≥ 0.17·kcal`), `moisture = [0, 0, 0, 0, 1]`.

2. **Humanitarian Nutritional Adequacy & Two-Layer Food-Defense Contract (`defaultBioLimits`):**
   - **Sphere Handbook (2018) & WHO/FAO/UNU (2007, TRS 935):** Daily ration energy `≥ 2,100 kcal/person-day`, protein `≥ 10%` of total energy (Sphere's `12%` upper figure is a population-planning band, not a toxicity ceiling), fat `≥ 17%` of total energy, adult reference lysine `≥ 30 mg/kg bw/day × 60 kg = 1.8 g/person-day` (`9/5 g`), Vitamin A `≥ 500 µg RAE/person-day`.
   - **NASEM / IOM DRI (2001) & WHO (2015):** Vitamin A Tolerable Upper Intake Level `≤ 3,000 µg RAE/person-day` (conservatively applied to total `vitA` including trace cornmeal carotenoids), and free-sugar cap modeled via `refined_sugar ≤ 0.05 kg/person-day` (`1/20 kg`, within `< 10%` of `2,100 kcal`).
   - **Two-Layer Mycotoxin Defense:**
     - **Layer 1 (Per-Lot Anti-Blending Quarantine, `checkBioCommodityValid`):** FDA CPG Sec. 555.400 / `21 U.S.C. 342(a)(1)` total aflatoxins `aflatoxin.hi ≤ 20 ppb` (blocks diluting `> 20 ppb` adulterated grain with clean grain before blending, and proves `bioCompliant_avgAflatoxin_le`: blended finished aflatoxin `≤ 20 ppb`) AND FDA 2010 DON advisory screening `don.hi ≤ 1,000 ppb` (`1 ppm`).
     - **Layer 2 (Aggregate Chronic Exposure, LP Row `8`):** JECFA 72nd Meeting (2010) DON PMTDI `≤ 1 µg/kg bw/day × 60 kg = 60 µg/person-day` across the combined diet, catching chronic staple overexposure even when every ingredient lot clears the `1 ppm` per-lot FDA screen.
   - **Logistics & Shelf Stability:** Free total ration mass `0.25 ≤ ∑ x_j ≤ 0.65 kg/person-day` (`1/4` to `13/20 kg`, moving beyond unit-sum `∑ x = 1`), shelf-stability average moisture `≤ 12%` (`3/25`, cleared via `SlabCore.massBox_ratio_le`), and finite depot stock caps `0 ≤ x_j ≤ caps[j]`.
   - **Stock Scenarios (`kg/person-day`):**
     - `baselineCaps := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 0]` (peacetime depot stocks; microbial protein undeployed);
     - `shockCaps := [7/20, 7/20, 0, 2/25, 1/20, 1/100, 0]` (legume blight / trade quarantine `dried_lentils = 0`);
     - `rescueCaps := [7/20, 7/20, 0, 2/25, 1/20, 1/100, 3/50]` (targeted `microbial_protein` single-cell biosecurity countermeasure `≤ 0.06 kg/person-day`).
   - **Explicit Exclusions (outside TCB):** Supplier COA honesty & bulk grain mycotoxin hot-spot sampling variance, DIAAS/PDCAAS protein digestibility, cooking nutrient losses & hydration water safety, acetylated/modified DON (`3-Ac-DON`, `15-Ac-DON`, `DON-3-G`) and non-modeled toxins (fumonisins, ochratoxin, T-2/HT-2), preformed vs carotenoid Vitamin A conservativeness, body-weight/age/pregnancy heterogeneity (`≠ 60 kg`), micronutrients beyond Vitamin A (`Vit C`, iron, folate, iodine, B-vitamins), spoilage/mold growth outside declared COA moisture/toxin bounds, and depot scoop errors outside `±δ_j`.

3. **Canonical 18-Row LPs & 3-Tier `1,000`-Person-Day Depot Batch Verification (`buildBioSlabLP`, `buildBioBoxLP`, `buildBioMassLP`, `buildBioScaleLP`):**
   - **Rows `0–1`:** `-∑ x ≥ -maxRationKg` (`0`), `+∑ x ≥ minRationKg` (`1`); **Rows `2–10`:** `kcal` (2), `protShare` (3), `fatShare` (4), `lysine` (5), `vitA_min` (6), `vitA_max` (7), `don_pmtdi` (8), `moisture_max` (9), `sugar_max` (10); **Rows `11–17`:** `-x_j ≥ -caps[j]` (`0..6`).
   - **Depot Scooping (`defaultBioDepot`):** `batchPersons = 1000`, `taus = [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 0]` (`±1.0 kg` grain/lentil sacks, `±0.2 kg` oil jerrycan, `±0.02 kg` premix scoop, `0` closed bins on sugar and microbial protein). Rows shift conservatively by $\sum |a_{ij}|\tau_j$ (absolute daily constraints and energy-share numerator rows `0–8, 10–17`), while the moisture ratio row `9` shifts by $\sum |(\text{maxMoisture} - \text{mois}_{ub,j})|\tau_j$ via `SlabCore.massBox_ratio_le`. Closed-bin (`taus[j] = 0 → masses[j] = 0`) and nonnegative exact box (`batchPersons * taus[j] ≤ masses[j]`) invariants are enforced upfront alongside Day-1 Gate-3 three-tier separation (Generic / Designated / Frozen), length-guarded `evaluateBioWithFarkas`, strict Python shape guards, manual `__slots__`, exact `Fraction` CSV ingestion, Unicode `Cc`/`Cf`/invisible hygiene, and single-pass witness emission.

4. **Verified Target Phase 8 Benchmark Numbers (`data/biosecurity_ration_stocks.csv`, USD/person-day, `ε = 0`):**
   - **Baseline Nominal Optimum (`baselineCaps`):** `150014473957/444962700000` (`$0.337139/person-day`).
   - **Baseline Independent-Box Optimum:** `145175334333/310184628250` (`$0.468029/person-day`; Box PoR `1474728563407594091/11266986913029900000` = `+$0.130889/person-day`).
   - **Baseline `SlabBox 5` Optimum:** `282834276453/631313576500` (`$0.448009/person-day`; Slab PoR `62289058445027051779/561821987092193100000` = `+$0.110870/person-day`).
   - **Box Over-Conservatism Eliminated:** `15681258557671753509/783295068143321744500` (`$0.020020/person-day`, `15.30%` of Box PoR; slab opt fails box Row `[2]` `kcal` only).
   - **Tight-Airlift Feasibility Separation (`maxRationKg = 14/25 = 0.56 kg/person-day`):** Independent box is **Farkas-infeasible** while `SlabBox 5` remains `.verified` at `11344722786627/24717026694370` (`$0.458984/person-day`).
   - **Case B (Storage Degradation + Chronic Toxin Trap):** Under worst-case mass-closed COA lots (`VitA` lower, `DON` upper, `Lys` lower, `kcal` lower), the nominal optimum fails DON (`202249/2730 ≈ 74.08 > 60 µg`), Vit A (`19621927366/66744405 ≈ 293.99 < 500 µg`), Lysine (`67897/45500 ≈ 1.4922 < 1.8 g`), and Energy (`< 2,100 kcal`), while the slab optimum holds `DON = 60`, `VitA = 500`, and `Lys = 436921381299/157828394125 ≈ 2.7683 g`.
   - **Shock S1 / Case C (Legume Quarantine `shockCaps`):** Certified `.infeasible` via both solver Farkas ray AND compact 5-row pure-lysine ray (`y_5=1, y_11=12/5, y_12=9/5, y_13=15, y_17=36`, shortfall `+33/100 g/day`).
   - **Rescue R1 Min-Cost (`rescueCaps`):** `40012614868347/75707063600000` (`$0.528519/person-day`; Cost of Shock = `7695908883931935604491/95589794175257930800000` = `+$0.080510/person-day`).
   - **Rescue R1 Min-Airlift-Mass (`rescueCaps`):** `887728901127/1783815116000` (`0.497657 kg/person-day`).
   - **`1,000`-Person-Day Scale-Robust Continuous Optimum (`defaultBioDepot`):** `11430027852967/25252543060000` (`$0.452629/person-day`; `x_j ≥ τ_j` on all 5 open bins).
   - **Executable `0.1 kg`-Grid `1,000`-Person-Day Depot Batch Sheet:** `[51, 349, 688/5, 95/2, 0, 8/5, 0]` kg (`586.7 kg` total) = `90761/200000` (`$0.453805/person-day`), `.verified` under all 3 tiers (`evaluateFrozenBioDepotSheet`); worst-case DON `5999/100 µg/day` (`1/100 µg/day` margin; out-of-box wheat sensitivity `1/28 kg ≈ 35.714 g` across `1,000` rations), worst VitA `25509/50 µg/day`, worst kcal `10500703/5000 kcal/day`.
   - **Case D (Food-Defense Rejections):** **D1** adulterated `35 ppb` aflatoxin cornmeal lot `[1/10, 1/4, 3/20, 1/20, 0, 1/500, 0]` rejected immediately as `.invalid` by Layer-1 anti-blending quarantine despite `5027/276 ≈ 18.21 ppb ≤ 20` blended average; **D2a** `[3/10, 3/20, 1/50, 1/25, 1/25, 1/100, 0]` fails `[2, 3, 5, 7, 8]`; **D2b** `[3/20, 1/4, 13/100, 1/20, 0, 1/500, 0]` fails `[8]` (`76 µg/day > 60` DON PMTDI) even though every lot clears FDA `1 ppm` screening.

5. **Gate 3 Addendum: Sphere Handbook 2018 Profile (Option C) and Scientific Scope (additive; §11.1–§11.4 numbers unchanged):**
   - **Two limit profiles (`P8-01`, Option C):** `defaultBioLimits` (`Lbio`) stays the historical `500 µg RAE` / Sphere 2011 house profile behind the 12 historical targets in §11.4. `sphere2018BioLimits` (`Lsphere`) is `{ defaultBioLimits with minVitAUg := 550 }`, per Sphere Handbook (2018) Appendix 6 (PDF p. 260): `2,100 kcal`, `53 g` / `10%` protein energy, `40 g` / `17%` fat energy, `550 µg RAE`. Designated and frozen wrappers: `checkDesignatedSphere2018DepotBatch` / `evaluateDesignatedSphere2018DepotBatch` and `checkFrozenSphere2018DepotSheet` / `evaluateFrozenSphere2018DepotSheet`.
   - **Verified Sphere 2018 targets (`data/biosecurity_ration_stocks.csv`, USD/person-day, `ε = 0`):**
     - Nominal: `151816069207/444962700000` (`$0.341188`).
     - Independent box: `293805435141/620369256500` (`$0.473598`).
     - `SlabBox 5`: `71587451082/157828394125` (`$0.453578`).
     - `1,000`-person-day scale optimum: `11570648967967/25252543060000` (`$0.458197`; `x_j ≥ τ_j` on all 7 bins, `checkBioScaleDeployable = true`).
     - `0.1 kg`-grid depot sheet `[51, 349, 1377/10, 237/5, 0, 19/10, 0]` kg (`587.0 kg`): `91833/200000` (`$0.459165`); worst vitamin A `13942/25 = 557.68 µg ≥ 550`, worst DON `11999/200 = 59.995 µg ≤ 60`, worst energy `1312528/625 = 2100.0448 kcal`.
     - Rescue R1 min-cost: `40434620271747/75707063600000` (`$0.534093`).
     - Rescue R1 min-mass: `888004455877/1783815116000` (`0.497812 kg/person-day`).
     - The historical sheet `[51, 349, 688/5, 95/2, 0, 8/5, 0]` is `.indeterminate` under `evaluateFrozenSphere2018DepotSheet` (worst vitamin A `25509/50 = 510.18 < 550 µg`, row 6).
   - **Fiber energy (`P8-02a`):** Fiber is counted at `0 kcal/g`. That is conservative only for the energy floor (row 2) and anti-conservative for the protein and fat energy-share floors (rows 3–4), because fermentable fiber (about `2 kcal/g`, FAO Food and Nutrition Paper 77) raises total energy. `bKcalKWith`, `bProtShareKWith` and `bFatShareKWith` take the fiber factor as a parameter (each equals the historical functional at `0`). At the historical depot box's `corner 0` lot the protein share has `1/10000 kcal` of slack at `0 kcal/g` and fails (`≈ 9.734% < 10%`) at `2 kcal/g` (`Phase8Gate3.corner0_fiber_energy`).
   - **DON scope (`P8-03`):** Row 8 is a parent-DON-only ration budget (`≤ 60 µg/person-day`, a `60 kg` reference adult, zero background diet). JECFA 72nd (2010) set a group PMTDI of `1 µg/kg bw/day` for DON + 3-Ac-DON + 15-Ac-DON (DON-3-glucoside excluded) and a group ARfD of `8 µg/kg bw`; equivalence with the group PMTDI needs external assays of the acetylated forms and of background exposure. FDA's `1 ppm` DON advisory applies to finished wheat products for human consumption; the `≤ 1,000 ppb` screen on non-wheat stocks is project policy.
   - **Lot screening (`P8-08`):** Layer-1 quarantine is a conservative screen on synthetic COA intervals, in the spirit of 21 CFR 117.110(b) (no blending of an adulterated lot with clean food), 21 U.S.C. 342(a)(1) and FDA CPG Sec. 555.400. It is not a legal adulteration finding, a verified COA, or evidence of adequate bulk mycotoxin sampling (FAO sampling review, ch. 5). Weighted-average moisture `≤ 12%` does not verify water activity (`a_w`) or microbial shelf stability.
   - **Depot margins (`P8-09`):** On the historical sheet four margins are thin: DON `1/100 µg/day` (`1/28 kg` wheat), protein energy share `1/10000 kcal/day` (`1/8982 kg` oil; `0.10 g` passes, `0.12 g` fails), cornmeal cap `0 kg` (`349 + 1 = 350 kg`; `+0.1 g` fails row 12) and energy `703/5000 kcal/day`. `bio_depot_sound` is a batch-mean result: it assumes homogeneous mixing and equal portions. Portions varying by `±0.1%` keep the mean but can put an individual portion past the `60 µg` DON corner. Operational guardbands and portion variability are deferred to Track E.
   - **API hardening (`P8-05`, `P8-06`, `P8-07`, `P8-10`):** `checkDesignatedBioScenario` / `evaluateDesignatedBioScenario` bind canonical roles and distinct trimmed names; the frozen `evaluateFrozenBaselineRation` / `evaluateFrozenShockRation` / `evaluateFrozenRescueRation` bind `Lbio` and `stocks7`. `checkBioScaleDeployable` + `checkBioScaleDeployable_implies_depot` turn a deployable scale optimum into a sound depot sheet. `BioSlabLotCompliant` / `BioBoxLotCompliant` combine lot membership with `BioCompliant` (`bioSlabCompliant_iff_lot`, `bioBoxCompliant_iff_lot`). `bioCompliant_protShare_ge` / `bioCompliant_fatShare_ge` give the share floors as true ratios when energy is positive (automatic when `0 < minKcal`).
   - **Observations, not invariants (`P8-12`):** Trace mass `< 0.03%` is an observation on the benchmark CSV, not a kernel invariant. `minLysineG` is gross compositional lysine (no DIAAS/PDCAAS). RAE is an activity unit, not compound mass. `maxSugarKg` caps the `.sugarStaple` role only. `maxVitAUg` applies the IOM preformed-vitamin-A UL conservatively to total RAE.
   - **Input integrity (`P8-04`, `P8-G01`, `P8-11`):** Every Phase 8 Python entry point materializes its sequence arguments once (lists, tuples, iterators and generators behave identically; `str`/`bytes` and non-iterables raise). `bio_rows` never zero-pads a short cap list, and `bio_failed_rows` rejects length mismatches. CSV names made only of control, separator or combining characters (e.g. `U+FE0F`, `U+0301`), or starting with a combining mark, are rejected; base letters with combining marks (`maïs`, `é_blé`) are accepted.

---

## 12. Phase 8.1: Operational Guardbands, Universal Fiber-Energy Uncertainty & Portion Heterogeneity (Track E)

Phase 8.1 closes Track E operational research (`P8-02b`, `P8-09` batch-mean caveat) as a strictly additive layer on untouched Phases 1–8: `SlabCore.lean`, `Certificates.lean`, `Checker.lean`, `Types.lean`, `BiosecurityRation.lean`, `data/*.csv`, all Phase 1–8 witness/regression modules, and all **49 closed benchmarks** stay frozen and unmodified. `RobustFormulation/BioOperational.lean` imports **only** `RobustFormulation.SlabCore`, `RobustFormulation.Checker`, and `RobustFormulation.BiosecurityRation` (zero meat, dairy, or CPG imports).

1. **Three Simultaneous Operational Uncertainty Extensions (Pure Linear Reduction):**
   - **Universal Fiber-Energy Uncertainty (`e_fib ∈ [0, fibMax]`, default `fibMax = 2000 kcal/kg`, closing `P8-02b`):** Because `0 ≤ c.fiber` on every admissible lot, `bKcalKWith 0 · c ≤ bKcalKWith e_fib · c` (worst energy floor at `e_fib = 0`, Row `2`) while `(bProtShareKWith p fibMax).eval c ≤ (bProtShareKWith p e_fib).eval c` and `(bFatShareKWith f fibMax).eval c ≤ (bFatShareKWith f e_fib).eval c` (worst minimum macronutrient shares at `e_fib = 2000 kcal/kg`, FAO FNP 77, Rows `3–4`). Universal compliance `∀ eFib ∈ [0, fibMax]` holds with zero bilinearity.
   - **Individual Portion-Size Heterogeneity (`α ∈ [1 - δ_p, 1 + δ_p]`, `0 ≤ δ_p < 1`, default `δ_p = 1/20 = ±5%`, closing `P8-09` batch-mean caveat):** For any recipient receiving fraction `α / P` of a homogeneously mixed `P`-person-day batch: absolute daily floors tighten to `(L + margin) / (1 - δ_p)` (`α = 1 - δ_p` worst case); absolute daily ceilings tighten to `(U - margin) / (1 + δ_p)` (`α = 1 + δ_p` worst case); homogeneous ratios (`protShare`, `fatShare`, `avgMoisture ≤ 12%`, `avgAflatoxin ≤ 20 ppb`) are invariant to `α > 0`. Depot stock caps and logistics airlift limits remain batch-level constraints.
   - **Explicit Operational Guardbands (`BioMargins`, `defaultBioMargins`):** `marginKcal := 25`, `marginProtShare := 1/200` (`+0.5%`), `marginFatShare := 1/200` (`+0.5%`), `marginLysineG := 0`, `marginVitAUg := 20`, `marginDonUg := 3`, `marginCapKg := 1/200` (`5 kg / 1,000 person-days` buffer on every positive-cap commodity via `tightenBioCaps`, rejecting `0 < cap < marginCapKg` without silent clamping). Monotonicity proved via `tightenBioOpLimits_monotone`.

2. **Resilient Reserve & Operational Depot Profile:**
   - **`resilientCaps := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 3/50]`:** Peacetime depot inventory augmented with `0.06 kg/person-day` zero-DON `microbial_protein` reserve.
   - **`resilientDepot := ⟨1000, [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 1/5000]⟩`:** `1,000`-person-day batch (`±1 kg` sacks on cereals/pulse, `±0.2 kg` oil jerrycan, closed `0` sugar chute, `±0.02 kg` premix scoop, `±0.2 kg` microbial protein bin).
   - **Explicit Remaining Exclusions (outside TCB):** Portion scaling assumes homogeneous batch mixing (does not model single-scoop segregation/demixing), and retains Phase 8 TCB exclusions (COA authenticity, FAO bulk mycotoxin sampling variance, acetylated/modified DON, DIAAS/PDCAAS, cooking losses, `a_w`/shelf life, additional micronutrients, non-`60 kg` sub-populations).

3. **Verified Target Phase 8.1 Benchmark Numbers (`data/biosecurity_ration_stocks.csv`, Sphere 2018 `550 µg`, `e_fib ∈ [0, 2000]`, USD/person-day, `ε = 0`):**
   - **Sphere 2018 Universal Fiber `[0, 2000]` Slab (`baselineCaps`, `δ_p = 0`):** `70956914784/153820375375` (`$0.461297/person-day`; Fiber-Energy PoR vs `e_fib = 0` is `1499258518804010706/194217782633127557375` = `+$0.007719`).
   - **Baseline `±2%` Portion Cliff (`baselineCaps`, `e_fib ∈ [0, 2000]`, `δ_p = 1/50`):** Certified **`.infeasible`** via Farkas ray (active rows `[2, 3, 4, 6, 8, 12, 13, 17]`) — proves peacetime stocks without resilient protein cannot clear even `±2%` portion variation under `550 µg` Vit A + `[0, 2000]` fiber.
   - **Resilient Depot `±2%` Slab (`resilientCaps`, `δ_p = 1/50`):** `4738604749783/9988966728125` (`$0.474384/person-day`).
   - **Resilient Depot `±5%` Slab (`resilientCaps`, `δ_p = 1/20`):** `156609901651393/312595899962500` (`$0.500998/person-day`).
   - **Resilient Depot `±5%` Scale LP (`resilientCaps`, `resilientDepot`, `δ_p = 1/20`):** `31833709962186283/62519179992500000` (`$0.509183/person-day`, `x_j ≥ τ_j` on all 7 bins, `checkBioOpScaleDeployable = true`).
   - **Rescue (`rescueCaps`, Legume Quarantine) `±5%` Slab (`δ_p = 1/20`):** `5870674289371301/10003068798800000` (`$0.586887/person-day`).
   - **Rescue (`rescueCaps`) `±10%` (`δ_p = 1/10`) Portion Cliff:** Certified **`.infeasible`** via Farkas ray (active rows `[2, 3, 6, 8, 10, 12, 13, 17]`).
   - **Full Guardbanded Resilient Scale LP (`sphere2018BioLimits` + `e_fib ∈ [0, 2000]` + `±5%` Portion + `defaultBioMargins` + `resilientDepot`):** `1382970729661884051/2498262283685000000` (`$0.553573/person-day`, `x_j ≥ τ_j` on all 7 bins, `checkBioOpScaleDeployable = true`).
   - **Executable `0.1 kg`-Grid Guardbanded `1,000`-Person-Day Depot Sheet (`[63/2, 3439/10, 1439/10, 318/5, 0, 17/10, 161/10]` kg = `600.7 kg`):** `277229/500000` (`$0.554458/person-day`), `.verified` under all 3 tiers (`evaluateFrozenOpDepotSheet`), clearing un-guardbanded `sphere2018BioLimits` + `e_fib ∈ [0, 2000]` + `±5%` portion + `resilientDepot` with slacks: `kcal/0.95 = 5049551/190000` (`+26.58`), `protShare(2000) = 316531/25000` (`+12.66`), `fatShare(2000) = 241274933/1000000` (`+241.27`), `lys/0.95 = 359001/237500` (`+1.51`), `vitA/0.95 = 260553/9500` (`+27.43`), `DON/1.05 = 5003/1750` (`+2.86`), `cornCap = 51/10000` (`5.1 kg`), `lentCap = 51/10000` (`5.1 kg`).

---

## 13. Phase 9: Hierarchical Allergen Cross-Contact, Rework Genealogy & Line Scheduling (`AllergenGraph`)

Phase 9 opens a **second discrete formal-verification engine** alongside `SlabCore.lean` as a strictly additive layer on baseline `v0.8.1` (`26cb180`). All Phases 1–8.1 Lean modules, `python/solve_and_emit.py`, `python/test_solve_and_emit.py`, the 5 existing CSV datasets, and all **58 closed benchmarks** (`7/7` witness files) remain completely untouched and byte-identical. `RobustFormulation/AllergenGraph.lean` has **zero imports** from `RobustFormulation` (pure core Lean `v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`/`ofReduceBool`, standard axioms only), paired with a standalone pure-stdlib Python emitter `python/allergen_verify.py` (`python/test_allergen_verify.py`, `--emit-phase9 RobustFormulation/Phase9Witnesses.lean`).

1. **Regulatory & Epistemic Architecture:**
   - **Two-Level FDA Allergen Taxonomy (`21 U.S.C. § 343(w)`, FALCPA + FASTER Act 2021 adding sesame effective Jan 1, 2023; FDA Final Guidance Edition 5, Jan 2025):**
     - `AllergenCategory`: all 9 U.S. major categories (`milk`, `egg`, `fish`, `crustaceanShellfish`, `treeNut`, `peanut`, `wheat`, `soybean`, `sesame`).
     - Specific-source subtypes (`Allergen`): `milk`, `egg`, `fish (FishSpecies)`, `crustaceanShellfish (ShellfishSpecies)`, `treeNut (TreeNutSpecies)`, `peanut`, `wheat`, `soybean`, `sesame`.
     - Exact **12 FDA Edition 5 recognized tree nuts** (`TreeNutSpecies`): `almond`, `blackWalnut`, `brazilNut`, `californiaWalnut`, `cashew`, `hazelnut`, `heartnut`, `macadamia`, `pecan`, `pineNut`, `pistachio`, `walnut`.
     - **Coconut** is explicitly excluded from `TreeNutSpecies` and `Allergen` per FDA Edition 5 (Jan 2025); coconut ingredients remain declared by common/usual name in the `21 CFR § 101.4` ingredient list (`non_major_ingredients`).
   - **Fail-Closed Epistemic States & Rework DAG:**
     - `AllergenProfile`: `.declared (direct : List Allergen) (supplierCC : List Allergen) | .unknown`. Any `.unknown` lot fails closed (`RunCompliant` / `checkScheduleSafe` reject `.unknown`).
     - Rework genealogy uses a directed acyclic graph (`ReworkEdge`, validated acyclic via strict topological rank `rank parent < rank child`, proving `¬ ReworkReachable u u`). Bottom-up transitive closure proves multi-hop rework carries every ancestor's `direct`, `supplierCC`, and `.unknown` flag to downstream runs (`rework_transitive_sound`).
   - **Separation of `21 CFR § 117.135(c)(2)(i)` Cross-Contact Control vs. `(c)(2)(ii)` Labeling & `(c)(3)` Sanitation:**
     - Equipment lines track **`unmitigatedResidue`**, **`belowLODHistory`**, and **`exposedUnknown`** distinctly.
     - `CleaningAction.validatedWetWash cleared swabBelowLOD` moves `cleared` from `unmitigatedResidue` into `belowLODHistory` **only** when `swabBelowLOD = true` (never claiming absolute zero residue); `dryBrush` and failed swabs (`swabBelowLOD = false`) clear nothing.
     - `RunCompliant` enforces simultaneously: (i) `effectiveDirect ⊆ declaredLabel`, (ii) `unmitigatedResidue(line before r) ⊆ effectiveDirect(r)`, (iii) `freeFromClaims` disjoint from all `effectiveDirect`, `effectiveSupplierCC`, `unmitigatedResidue`, and `belowLODHistory`, (iv) valid acyclic non-unknown rework, and (v) non-`.unknown` profile. Precautionary allergen labeling (`"May contain"`, `palDeclared`) **never** satisfies cross-contact control `(ii)` (`pal_does_not_excuse_cross_contact`).
   - **Four-Valued Verdict Semantics (`AllergenVerdict`):** `.verified | .infeasible | .indeterminate | .invalid`.

2. **Combinatorial Scheduling Optimality (Dilworth Antichain Lower Bound):**
   - **Lemma (`no_wash_between_implies_subset`):** Between any two runs on the same line with zero intervening effective washes, the earlier run's effective direct allergens remain unmitigated and must be a subset of the later run's effective direct allergens.
   - **Theorem (`antichain_wash_lower_bound`):** For any finite pairwise-incomparable antichain `K` of length `k` covered by a single-line safe schedule `sched`, `changeoverWashCount sched ≥ K.length - 1` across **every permutation** (no brute-force `n!` enumeration needed).
   - `evaluateScheduleWithAntichain`: returns `.infeasible` whenever inputs are valid and an antichain `K` covered by the catalog has `K.length > maxWashes + 1`.

3. **Verified Target Phase 9 Benchmarks (`data/allergen_skus.csv`):**
   - **B1 — 5-SKU Chain Optimum (`SKU0, SKU1, SKU2, SKU4, SKU5` on `Line_A`):** `0` washes `.verified` (`changeoverWashCount = 0`).
   - **B2 — 6-SKU Antichain (`SKU0..SKU5`, `K₂ = {SKU2 almond, SKU3 walnut}`):**
     - `0` washes **`.infeasible`** across all `6! = 720` permutations (`antichain_wash_lower_bound`).
     - `1`-wash optimal schedule `[SKU0, SKU1, SKU3] --(wash [treeNut .walnut])--> [SKU2, SKU4, SKU5]` **`.verified`** (`changeoverWashCount = 1`).
     - **9-Bit Category Collapse Separation (`nineBit_false_zero_wash_separation`):** Demonstrates that a nine-category allergen mask falsely accepts a zero-wash walnut-to-almond transition (`[SKU0, SKU1, SKU3, SKU2, SKU4, SKU5]`) that the species-aware model rejects because of unmitigated modeled walnut residue. This represents a potential allergen cross-contact hazard relevant to `21 CFR §117.135(c)(2)(i)` and `(c)(3)`. Actual allergen transfer, product adulteration, and statutory misbranding determinations remain outside the formal model (FDA Final Guidance Edition 5, D.11, distinguishes unintended cross-contact from ingredient declaration).
   - **B3 — 7-SKU Size-3 Antichain (`SKU0..SKU6`, `K₃ = {SKU2, SKU3, SKU6}`):**
     - `≤ 1` wash **`.infeasible`** across all `7! = 5,040` permutations.
     - `2`-wash optimal schedule `[SKU0, SKU1, SKU6] --(wash [egg, wheat])--> [SKU3] --(wash [treeNut .walnut])--> [SKU2, SKU4, SKU5]` **`.verified`** (`changeoverWashCount = 2`).
   - **B4 — Case B (2-Hop Rework Recall Trap):** `Run 0 (SKU5, sesame) → Run 1 (SKU4 + sesame declared) → Run 2 (SKU2, omitted sesame)` fails **`.indeterminate`** with kernel proof `.sesame ∈ effectiveDirect ∧ .sesame ∉ declaredLabel`.
   - **B5 — Cases C & D (Adversarial Rejections):** Rework cycle (`.invalid`), `.unknown` ingredient lot (`.invalid`), PAL `"May contain"` with unmitigated cross-contact (`.indeterminate`), `dryBrush` (`.indeterminate`), failed swab (`swabBelowLOD = false`, `.indeterminate`), rework clashing with `"sesame"` free-from claim (`.indeterminate`).
   - **B6 — Case E (FDA Edition 5 Coconut Boundary):** `SKU0` (`shredded_coconut` in `21 CFR § 101.4` non-major list, `direct = []`) passes at slot `0` with `0` washes.
   - **B7 — Case F (Dedicated Line vs. `< LOD` Wet-Washed Line Epistemology):** `SKU0` on dedicated `Line_B` satisfies both `checkScheduleSafe` (`21 CFR § 117.135`) and `checkStrictDedicatedSafe` (`belowLODHistory = []`, plus the conservative internal `Line_B` major-allergen-free policy; this is modeled schedule dedication, not independently validated physical facility segregation, which remains a trusted premise). On shared `Line_A`, `SKU0` after **milk** + `< LOD` wet wash passes `checkScheduleSafe` (satisfies the modeled sanitation and cross-contact constraints) while failing `checkStrictDedicatedFree` (`milk ∈ belowLODHistory`, failing conservative house `"dedicated free-from line"` policy); `Line_A` after **walnut** + `< LOD` wet wash fails `checkScheduleSafe` directly (`.indeterminate`, violating rule `(iii)` because `SKU0` claims `tree_nut`-free).

4. **Trusted Computing Base (TCB) & Exclusions:**
   - **Six legal / epistemic levels (kept separate in the Lean docstrings, the Python banner and the generated witnesses):** (1) `21 U.S.C. § 343(w)`: direct major-allergen ingredients, including rework carry-in, are declared; (2) `21 U.S.C. § 343(a)`: truthful labels (free-from claims, `"May contain"`; `LabelConsistent`); (3) `21 CFR § 117.135(c)(2)(i)/(ii)` and `(c)(3)`: preventive allergen cross-contact, labeling and sanitation controls; (4) `21 CFR § 101.4(a)`: ordinary ingredient naming for non-major allergenic ingredients such as coconut; (5) FDA Final Guidance, Edition 5 (Jan 2025, non-binding): the 12 recognized tree nuts, coconut excluded, PAL voluntary and no substitute for controls; (6) conservative internal plant policy: `Line_B` major-allergen-free (modeled schedule dedication, not validated physical segregation), a dedicated line has no below-LOD history, free-from claims have zero tolerance for below-LOD history, and unresolved possible exposure (`unresolvedPossibleExposure`: supplier and equipment cross-contact not already an effective direct ingredient) carries a `"May contain"` statement.
   - **Precautionary labeling, three separate senses:** (a) voluntary FDA PAL (Edition 5, D.11–D.15, non-binding): truthful under `21 U.S.C. § 343(a)`, never a substitute for `§ 343(w)` declaration or cGMP preventive controls, and never naming an effective direct ingredient; (b) the conservative internal plant labeling policy in (6) (`unresolvedPossibleExposure ⊆ palDeclared`, `Line_B` allergen-free rule, below-LOD history blocking free-from claims); (c) independent hazard assessment and `21 CFR § 117.135` preventive controls, which the model does not represent. A PAL statement alone is not proof of adequate physical risk control; actual allergen transfer, physical facility segregation, adulteration and statutory misbranding determinations lie outside the formal model.
   - **Label exactness (WR-09, Bryan Decision 1, v0.9.0):** `LabelConsistent` also requires `DisjointSet declaredLabel palDeclared` (no allergen is named by both "Contains" and "May contain"; FDA Edition 5 D.14, `21 U.S.C. § 343(a)`) and `SubSet declaredLabel effectiveDirect` (no unmodeled extra direct declaration). With rule (i) of `RunCompliant`, `declaredLabel` equals `effectiveDirect` as a set on every compliant run (`runCompliant_label_exact`). `CrossContactSafe` stays independent of both labels, and `runCompliant_pal_witness` still holds.
   - Trusted (outside Lean kernel): analytical swab limit of detection (LOD), swabbing site selection on physical equipment, supplier allergen COA and master BOM fidelity, shop-floor adherence to validated sanitation SOPs, clinical eliciting-dose (`ED01`/`ED05`) thresholds, and non-U.S. regulatory allergen lists (e.g., EU-14 Annex II, sulfites `≥ 10 ppm`, gluten). All data in `data/allergen_skus.csv` are synthetic benchmark specifications.
   - Explicit exclusions: protein derivatives (e.g., `sodium_caseinate` → milk, `tahini` → sesame) are not resolved (Python screens canonical major-allergen tokens in `non_major_ingredients` only); `21 U.S.C. § 321(qq)(2)(A)–(B)` highly refined oil and petition / notification exemptions; FDA *Seafood List* species lookup (fish and Crustacean shellfish are modeled with a fixed species list); a physically clean line at the start of each evaluated shift (`emptyLineState`) unless shifts are chained with `finalLineState` / `evaluateScheduleFrom`; and below-LOD concentration or dilution across rework generations.
