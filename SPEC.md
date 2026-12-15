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

## 6. 4-Phase Roadmap

- **Phase 1 (Complete):** Repo skeleton, hardened `SPEC.md`, COA CSV with roles/protein groups, compiling starter Lean 4 types/checker.
- **Phase 2 (Complete + Closed):** Core theorems proved (`435939c`); adversarial audit remediated (`5367e25`, `47f10e3`, `6788309`).
- **Phase 3 (Complete + Closed):** Python `Decimal`-validated HiGHS solver $\to$ `Witnesses.lean` Cases A–D, canonical LP bridge, cross-SciPy determinism (`ad62966`).
- **Phase 4 (Active — Coupled Mass-Closure Simplex):** Physical mass conservation $f_j + w_j + p_j + s_j \le 1$ via exact Lagrangian duality ($\lambda \in \{0, 1\}$) in additive modules (`CoupledSimplex.lean`, `Phase4Witnesses.lean`, `Phase4Regressions.lean`).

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
