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
- **Phase 5 (Active — Two-Sided Residual Closure, Operational Guardbands & Weighing Robustness):** Two-layer additive expansion separating category-agnostic mathematics (`SlabCore.lean`) from USDA FSIS sausage adapters (`ResidualSlab.lean`, `OperationalMargins.lean`, `Phase5Witnesses.lean`, `Phase5Regressions.lean`).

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
