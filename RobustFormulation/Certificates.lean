import RobustFormulation.Types

/-!
# LP certificates (SPEC.md §3, theorems 2 and 3)

Vectors are `Nat → Rat` read over an explicit dimension and matrices are `Nat → Nat → Rat`
(row `i`, column `j`), so sums never depend on list lengths. `Vec.ofList` / `Mat.ofLists`
convert solver output (lists) into this form; missing entries read as `0`.
-/

namespace RobustFormulation

abbrev Vec := Nat → Rat
abbrev Mat := Nat → Nat → Rat

def Vec.ofList (l : List Rat) : Vec := fun i => l.getD i 0
def Mat.ofLists (rows : List (List Rat)) : Mat := fun i j => (rows.getD i []).getD j 0

/-- `∑_{j < n} u j * v j`. -/
def dot : Nat → Vec → Vec → Rat
  | 0, _, _ => 0
  | n + 1, u, v => dot n u v + u n * v n

/-- `(A x)_i = ∑_{j < n} A i j * x j`. -/
def mulVec (A : Mat) (n : Nat) (x : Vec) : Vec := fun i => dot n (A i) x

/-- `(yᵀ A)_j = ∑_{i < m} y i * A i j`. -/
def vecMul (m : Nat) (y : Vec) (A : Mat) : Vec := fun j => dot m y (fun i => A i j)

theorem dot_comm (n : Nat) (u v : Vec) : dot n u v = dot n v u := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot]; rw [ih]; grind

theorem dot_add_left (n : Nat) (u v w : Vec) :
    dot n (fun j => u j + v j) w = dot n u w + dot n v w := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [dot]; rw [ih]; grind

theorem dot_smul_left (n : Nat) (k : Rat) (u w : Vec) :
    dot n (fun j => k * u j) w = k * dot n u w := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => simp only [dot]; rw [ih]; grind

/-- Termwise comparison against a nonnegative weight vector. -/
theorem dot_le_dot (n : Nat) (u v w : Vec) (huv : ∀ j < n, u j ≤ v j)
    (hw : ∀ j < n, 0 ≤ w j) : dot n u w ≤ dot n v w := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
      have h1 := ih (fun j hj => huv j (by omega)) (fun j hj => hw j (by omega))
      have h2 := Rat.mul_le_mul_of_nonneg_right (huv n (by omega)) (hw n (by omega))
      simp only [dot]
      grind

theorem dot_nonneg (n : Nat) (u w : Vec) (hu : ∀ j < n, 0 ≤ u j)
    (hw : ∀ j < n, 0 ≤ w j) : 0 ≤ dot n u w := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih =>
      have h1 := ih (fun j hj => hu j (by omega)) (fun j hj => hw j (by omega))
      have h2 := Rat.mul_nonneg (hu n (by omega)) (hw n (by omega))
      simp only [dot]
      grind

/-- `dot` only reads the first `n` entries of its second argument. -/
theorem dot_congr_right (n : Nat) (w u v : Vec) (h : ∀ j < n, u j = v j) :
    dot n w u = dot n w v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [dot]
      rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem dot_zero_left (n : Nat) (w : Vec) : dot n (fun _ => 0) w = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot]; rw [ih]; grind

/-- Exchange of summation order: `yᵀ (A x) = (yᵀ A) x`. -/
theorem dot_mulVec (m n : Nat) (A : Mat) (x y : Vec) :
    dot m y (mulVec A n x) = dot n (vecMul m y A) x := by
  induction m with
  | zero =>
      have e : vecMul 0 y A = fun _ => 0 := by funext j; rfl
      rw [e, dot_zero_left]
      rfl
  | succ m ih =>
      simp only [dot]
      have hsplit : dot n (vecMul (m + 1) y A) x =
          dot n (vecMul m y A) x + y m * dot n (A m) x := by
        have e : vecMul (m + 1) y A = fun j => vecMul m y A j + y m * A m j := by
          funext j; simp only [vecMul, dot]
        rw [e, dot_add_left, dot_smul_left]
      rw [hsplit, ← ih]
      simp only [mulVec]

/-- Rational primal-dual pair supplied by an external LP solver (HiGHS/SciPy)
    to certify ε-optimality via Weak Duality (`c^T x - b^T y ≤ eps`). -/
structure PrimalDualCert where
  primal : List Rat
  dual : List Rat
  primalObj : Rat
  dualObj : Rat
  epsilon : Rat
  deriving Repr

/-- Rational Farkas ray `y` certifying robust infeasibility (`y^T M ≥ 0 ∧ y^T b < 0`). -/
structure FarkasCert where
  ray : List Rat
  deriving Repr

/-! ## Theorem 2: Weak duality -/

/-- **WeakDuality** (SPEC.md §3.2). Primal `min cᵀx` s.t. `A x ≥ b`, `x ≥ 0`;
    dual `max bᵀy` s.t. `Aᵀ y ≤ c`, `y ≥ 0`. Every dual-feasible value bounds every
    primal-feasible value from below. -/
theorem weakDuality (m n : Nat) (A : Mat) (b c x y : Vec)
    (hx : ∀ j < n, 0 ≤ x j) (hy : ∀ i < m, 0 ≤ y i)
    (hprimal : ∀ i < m, b i ≤ mulVec A n x i)
    (hdual : ∀ j < n, vecMul m y A j ≤ c j) :
    dot m b y ≤ dot n c x := by
  have h1 := dot_le_dot m b (mulVec A n x) y hprimal hy
  have h2 := dot_le_dot n (vecMul m y A) c x hdual hx
  have h3 := dot_mulVec m n A x y
  rw [dot_comm m (mulVec A n x) y] at h1
  grind

/-- ε-optimality: a primal-feasible `x` whose gap to a dual-feasible `y` is at most `ε`
    is within `ε` of every primal-feasible point. -/
theorem epsOptimal (m n : Nat) (A : Mat) (b c x y : Vec) (ε : Rat)
    (_hx : ∀ j < n, 0 ≤ x j) (hy : ∀ i < m, 0 ≤ y i)
    (_hprimal : ∀ i < m, b i ≤ mulVec A n x i)
    (hdual : ∀ j < n, vecMul m y A j ≤ c j)
    (hgap : dot n c x - dot m b y ≤ ε) :
    ∀ x' : Vec, (∀ j < n, 0 ≤ x' j) → (∀ i < m, b i ≤ mulVec A n x' i) →
      dot n c x ≤ dot n c x' + ε := by
  intro x' hx' hp'
  have := weakDuality m n A b c x' y hx' hy hp' hdual
  grind

/-! ## Theorem 3: Farkas certificates -/

/-- **Farkas** (SPEC.md §3.3), equality form: `yᵀM ≥ 0 ∧ yᵀb < 0 → ¬∃ x ≥ 0, M x = b`. -/
theorem farkas (m n : Nat) (M : Mat) (b y : Vec)
    (hyM : ∀ j < n, 0 ≤ vecMul m y M j) (hyb : dot m y b < 0) :
    ¬ ∃ x : Vec, (∀ j < n, 0 ≤ x j) ∧ (∀ i < m, mulVec M n x i = b i) := by
  rintro ⟨x, hx, hMx⟩
  have hnn := dot_nonneg n (vecMul m y M) x hyM hx
  have hswap := dot_mulVec m n M x y
  have hsame : dot m y (mulVec M n x) = dot m y b := dot_congr_right m y _ _ hMx
  grind

/-- **Farkas** (SPEC.md §3.3), inequality form:
    `y ≥ 0 ∧ yᵀA ≤ 0 ∧ yᵀb > 0 → ¬∃ x ≥ 0, A x ≥ b`. -/
theorem farkasIneq (m n : Nat) (A : Mat) (b y : Vec)
    (hy : ∀ i < m, 0 ≤ y i) (hyA : ∀ j < n, vecMul m y A j ≤ 0) (hyb : 0 < dot m y b) :
    ¬ ∃ x : Vec, (∀ j < n, 0 ≤ x j) ∧ (∀ i < m, b i ≤ mulVec A n x i) := by
  rintro ⟨x, hx, hAx⟩
  have h1 := dot_le_dot m b (mulVec A n x) y hAx hy
  rw [dot_comm m b y, dot_comm m (mulVec A n x) y, dot_mulVec] at h1
  have h2 := dot_le_dot n (vecMul m y A) (fun _ => 0) x hyA hx
  rw [dot_zero_left] at h2
  grind

end RobustFormulation
