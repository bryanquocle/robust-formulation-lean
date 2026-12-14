# Specification: Robust Food Formulation Under Ingredient Variability

- **Target Benchmark:** USDA FSIS Cooked Sausage (`9 CFR 319.180`, `9 CFR 318.22(b)`, `9 CFR 424.21(c)`) under supplier COA box uncertainty $A \in [\underline{A}, \overline{A}]$ and smokehouse cook yield $Y \in [\underline{Y}, \overline{Y}]$.
- **Toolchain:** `leanprover/lean4:v4.36.0` (core Lean 4 only; no Mathlib).

---

## 1. Decision Variables, Roles & Yield Mapping

For raw ingredient blend vector $x \in \mathbb{Q}^n$:
- Non-negativity & unit raw batch mass: $x_j \ge 0$, $\sum_{j=1}^n x_j = 1$.
- Each ingredient $j$ carries an `IngredientRole` (`skeletalMeat | waterIce | binderSPI | salt | seasoning`), a `ProteinGroup` (`group1 | group2 | none` per `9 CFR 318.22`), and COA uncertainty intervals for fat $f_j \in [\underline{f}_j, \overline{f}_j]$, moisture $w_j \in [\underline{w}_j, \overline{w}_j]$, protein $p_j \in [\underline{p}_j, \overline{p}_j]$, and salt $s_j \in [\underline{s}_j, \overline{s}_j]$.
- Let raw totals be $F_{\text{raw}} = \sum f_j x_j$, $W_{\text{raw}} = \sum w_j x_j$, $P_{\text{raw}} = \sum p_j x_j$, $P_{1,\text{raw}} = \sum_{j \in \text{group1}} p_j x_j$, $P_{2,\text{raw}} = \sum_{j \in \text{group2}} p_j x_j$, and $S_{\text{raw}} = \sum s_j x_j$.
- **Smokehouse Cook Yield ($Y \in [\underline{Y}, \overline{Y}]$, default $[0.88, 0.92]$):** Under moisture-only cook shrink ($\Delta W_{\text{cook}} = 1 - Y$), finished-product fractions are:
  $$F_{\text{fin}} = \frac{F_{\text{raw}}}{Y},\quad W_{\text{fin}} = \frac{W_{\text{raw}} - (1 - Y)}{Y},\quad P_{\text{fin}} = \frac{P_{\text{raw}}}{Y},\quad P_{2,\text{fin}} = \frac{P_{2,\text{raw}}}{Y},\quad S_{\text{fin}} = \frac{S_{\text{raw}}}{Y}.$$

---

## 2. Regulatory & Identity Constraints (Hardened)

Source check (2026-12-14, eCFR Title 9 current to 2026-12-10): constraints 2, 3, 4 are regulatory; constraints 1 and 5 are **house product specs**, not regulation. See `DECISIONS.md`.

1. **Skeletal Meat Identity Floor (house spec):** `9 CFR 319.180(a)` requires the product to be prepared from raw skeletal muscle meat (poultry capped at 15% of total ingredients excluding water) but sets no numeric meat minimum; the 0.65 floor is a design choice that encodes that identity requirement.
   $$\sum_{j \in \text{skeletalMeat}} x_j \ge 0.65 \quad (\text{raw batch basis})$$
2. **Isolated Soy Protein (SPI) Cap (`9 CFR 424.21(c)`, binders table: isolated soy protein, sausage as provided for in Part 319, "2 percent"):** The table does not state the basis (formulation vs. finished product); capping raw SPI at $0.02\,\underline{Y}$ satisfies both readings.
   $$\sum_{j \in \text{binderSPI}} x_j \le 0.02\,\underline{Y}$$
3. **Finished Fat Ceiling (`9 CFR 319.180(a)`, not more than 30 percent fat):**
   $$F_{\text{raw}} \le 0.30\,\underline{Y}$$
4. **Finished Fat + Added Water Ceiling (`9 CFR 319.180(a)`, no more than 40 percent fat + added water; added water per `9 CFR 318.22(b)`, footnote: AW = TW − (TP − (P − 1.0))·4):** The $\max(0, \cdot)$ is our interpretation for $P_2 < 1\%$; it gives a smaller indigenous-water credit than the literal formula, so it is conservative.
   With $\text{AW} = W_{\text{fin}} - 4\big(P_{\text{fin}} - \max(0, P_{2,\text{fin}} - 0.01)\big)$, clearing $Y > 0$ yields two exact linear inequalities (both tightest at highest yield $\overline{Y}$, and both required simultaneously so compliance holds regardless of which $\max$ branch is active):
   - **Branch 1 ($P_{2,\text{fin}} \le 0.01$):** $F_{\text{raw}} + W_{\text{raw}} - 4 P_{\text{raw}} \le 1 - 0.60\,\overline{Y}$
   - **Branch 2 ($P_{2,\text{fin}} \ge 0.01$):** $F_{\text{raw}} + W_{\text{raw}} - 4 P_{1,\text{raw}} \le 1 - 0.56\,\overline{Y}$
5. **Finished Protein Floor, Salt Band & Seasoning Target (house product spec, not regulatory):**
   - Protein floor: $P_{\text{raw}} \ge 0.12\,\overline{Y}$
   - Salt band: $0.018\,\overline{Y} \le S_{\text{raw}} \le 0.022\,\underline{Y}$
   - Seasoning/cure target: $x_{\text{seasoning\_cure}} = 0.015$

---

## 3. Core Theorems to Prove (Phase 2)

1. **`BoxRobust`:** $\forall x \ge 0,\; \forall A \in [\underline{A}, \overline{A}],\; \forall Y \in [\underline{Y}, \overline{Y}]$, worst-case endpoint compliance across both `9 CFR 318.22(b)` branches and yield extremes implies finished-product compliance for every realization in the COA box and yield interval.
2. **`WeakDuality`:** For primal-feasible $x \ge 0$ ($A x \ge b$) and dual-feasible $y \ge 0$ ($A^T y \le c$), $b^T y \le c^T x$, certifying $\epsilon$-optimality when $c^T x - b^T y \le \epsilon$.
3. **`Farkas`:** $y^T M \ge 0 \land y^T b < 0 \implies \neg \exists x \ge 0,\; M x = b$, providing an independently checkable certificate of robust infeasibility.
4. **`Checker` Soundness:** A computable `Bool` verifier proved sound (`checkRobust ... = true → ∀ A ∈ Box, ∀ Y ∈ [Y_lo, Y_hi], Compliant A Y x`).

---

## 4. Four-Valued Verdict Contract & Phase 3 Test Cases

Every evaluation returns `verified | infeasible | indeterminate | invalid`:
- **`verified`**: All admissible realizations in the COA box and yield interval satisfy every constraint.
- **`infeasible`**: Verified Farkas certificate proves no non-negative blend satisfies the robust constraints.
- **`indeterminate`**: Interval uncertainty overlaps a regulatory boundary or optimality gap exceeds $\epsilon$.
- **`invalid`**: Input intervals ($\text{lo} > \text{hi}$), yield bounds, weights, or metadata fail validity checks.

**Phase 3 Required Regression Witnesses (`Witnesses.lean`):**
- **Case A (Passing Robust Witness):** Legally compliant meat sausage passing across full COA box & yield $[0.88, 0.92]$, reporting exact Price of Robustness.
- **Case B (Nominal-Passes / Robust-Fails Counterexample):** Nominal blend looks legal, rejected by Lean with an explicit adversarial COA/yield realization.
- **Case C (Farkas Robustly Infeasible Witness):** Over-wide COA variance triggers a verified Farkas infeasibility ray.
- **Case D (Regulatory Loophole Regression Test):** Meatless soy–water slurry (`0% beef, 0% pork, 76.8% water, 20% SPI, 1.7% salt, 1.5% seasoning`) must be **rejected** independently by the house skeletal-meat floor (encoding the `9 CFR 319.180(a)` identity requirement), `9 CFR 424.21(c)` 2% SPI cap, and `9 CFR 318.22(b)` Group 2 added-water formula.

---

## 5. Trusted Computing Base (TCB)

| Layer | Axiomatized / Assumed | Mechanically Proved in Lean 4 |
| --- | --- | --- |
| Regulatory spec | `9 CFR 319.180(a)` fat and fat + added water limits, `318.22(b)` added-water formula, `424.21(c)` 2% SPI cap; house specs: $0.65$ skeletal-meat floor, protein floor, salt band, seasoning target | Universal satisfaction across all $A \in [\underline{A}, \overline{A}]$ and $Y \in [\underline{Y}, \overline{Y}]$ |
| Cook physics | Moisture-only smokehouse cook shrink ($\Delta W_{\text{cook}} = 1 - Y$) with zero fat/protein/salt drip loss | Exact linear yield reduction and two-branch `max` soundness |
| Physical inputs | Supplier COA intervals $[\underline{A}_{ij}, \overline{A}_{ij}]$, `IngredientRole`, `ProteinGroup`, homogeneity | Interval soundness, weak duality, Farkas infeasibility |
| Solver | External LP solver (SciPy/HiGHS) produces candidate $(x^*, y^*)$ | Checker rejects floating-point drift, loophole blends, or invalid certificates |
| Out of scope (v1) | Nitrite/cure ppm limits, allergen/finished-product labeling (`21 CFR`/`9 CFR 317`), microbial lethality | Explicitly excluded; must be verified outside this kernel before commercial release |

---

## 6. 4-Phase Roadmap

- **Phase 1 (Complete):** Repo skeleton, hardened `SPEC.md`, COA CSV with roles/protein groups, compiling starter Lean 4 types/checker.
- **Phase 2 (Next — Claude):** Prove `BoxRobust` (with yield $Y$ and both `318.22(b)` branches), `WeakDuality`, `Farkas`, and `checkRobust_sound` with zero `sorry`s.
- **Phase 3 (Claude + Gemini audit):** Python HiGHS solver $\to$ `Witnesses.lean` generator covering Cases A–D.
- **Phase 4 (Optional V2):** Coupled physical simplex uncertainty $f_j + w_j + p_j + \text{ash}_j = 1$ to tighten conservative box bounds.
