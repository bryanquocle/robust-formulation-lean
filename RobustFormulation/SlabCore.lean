/-!
# SlabCore: category-agnostic slab and mass-box mathematics (SPEC.md §8.1, Phase 5 Layer 1)

This module imports nothing from the project and mentions no FSIS type. Vectors are
`Nat → Rat` read over an explicit dimension `n`, as in `Certificates.lean`.

* `SlabBox n`: component intervals `lo i ≤ c i ≤ hi i` plus two-sided sum closure
  `sumLo ≤ ∑ c ≤ sumHi`, with a Boolean validity check and constructive non-emptiness.
* `slabUpper` / `slabLower`: the signed Lagrangian dual bound of `∑ k i * c i` over a slab,
  minimized over the multipliers `λ ∈ {0} ∪ {k i}` (the breakpoints of the piecewise-linear dual).
  Soundness is proved for every `k`, with no coefficient restriction.
* `MassBox` ratio clearing: a ratio `∑ a j m j / ∑ m j` over an interval box of masses is
  bounded by clearing the positive denominator; the symmetric scale-tolerance corollaries
  shift the right-hand side by `∑ |a j - rhs| τ j`.
-/

namespace RobustFormulation

/-! ## Finite sums -/

/-- `∑_{i < n} f i`. -/
def vsum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => vsum n f + f n

theorem vsum_zero (f : Nat → Rat) : vsum 0 f = 0 := rfl
theorem vsum_succ (n : Nat) (f : Nat → Rat) : vsum (n + 1) f = vsum n f + f n := rfl

theorem vsum_add (n : Nat) (f g : Nat → Rat) :
    vsum n (fun i => f i + g i) = vsum n f + vsum n g := by
  induction n with
  | zero => simp only [vsum]; grind
  | succ n ih => simp only [vsum]; rw [ih]; grind

theorem vsum_smul (n : Nat) (c : Rat) (f : Nat → Rat) :
    vsum n (fun i => c * f i) = c * vsum n f := by
  induction n with
  | zero => simp only [vsum]; grind
  | succ n ih => simp only [vsum]; rw [ih]; grind

theorem vsum_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i < n, f i = g i) : vsum n f = vsum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [vsum]
      rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem vsum_le {n : Nat} {f g : Nat → Rat} (h : ∀ i < n, f i ≤ g i) : vsum n f ≤ vsum n g := by
  induction n with
  | zero => simp only [vsum]; grind
  | succ n ih =>
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      simp only [vsum]; grind

theorem vsum_neg (n : Nat) (f : Nat → Rat) : vsum n (fun i => -f i) = -vsum n f := by
  have := vsum_smul n (-1) f
  have e : vsum n (fun i => -f i) = vsum n (fun i => -1 * f i) := vsum_congr (fun i _ => by grind)
  rw [e, this]; grind

theorem vsum_sub (n : Nat) (f g : Nat → Rat) :
    vsum n (fun i => f i - g i) = vsum n f - vsum n g := by
  have e : vsum n (fun i => f i - g i) = vsum n (fun i => f i + -g i) := vsum_congr (fun i _ => by grind)
  rw [e, vsum_add, vsum_neg]; grind

theorem vsum_const_mul_left (n : Nat) (f : Nat → Rat) (c : Rat) :
    vsum n (fun i => f i * c) = vsum n f * c := by
  have e : vsum n (fun i => f i * c) = vsum n (fun i => c * f i) := vsum_congr (fun i _ => by grind)
  rw [e, vsum_smul]; grind

/-- `p i = true` for every `i < n`. -/
def allLt (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem allLt_sound {n : Nat} {p : Nat → Bool} (h : allLt n p = true) : ∀ i < n, p i = true := by
  intro i hi
  simp only [allLt, List.all_eq_true, List.mem_range] at h
  exact h i hi

/-- `|d|` without importing an order library. -/
def qabs (d : Rat) : Rat := if 0 ≤ d then d else -d

/-! ## Slab boxes and constructive non-emptiness -/

/-- Component intervals over `n` coordinates plus two-sided closure of their sum. -/
structure SlabBox (n : Nat) where
  lo : Nat → Rat
  hi : Nat → Rat
  sumLo : Rat
  sumHi : Rat

def SlabBox.InSlab {n : Nat} (s : SlabBox n) (c : Nat → Rat) : Prop :=
  (∀ i < n, s.lo i ≤ c i ∧ c i ≤ s.hi i) ∧ s.sumLo ≤ vsum n c ∧ vsum n c ≤ s.sumHi

def SlabBox.Valid {n : Nat} (s : SlabBox n) : Prop :=
  (∀ i < n, s.lo i ≤ s.hi i) ∧ s.sumLo ≤ s.sumHi ∧ vsum n s.lo ≤ s.sumHi ∧ s.sumLo ≤ vsum n s.hi

def checkSlabBoxValid {n : Nat} (s : SlabBox n) : Bool :=
  allLt n (fun i => decide (s.lo i ≤ s.hi i)) && decide (s.sumLo ≤ s.sumHi) &&
    decide (vsum n s.lo ≤ s.sumHi) && decide (s.sumLo ≤ vsum n s.hi)

theorem checkSlabBoxValid_sound {n : Nat} {s : SlabBox n} (h : checkSlabBoxValid s = true) :
    s.Valid := by
  simp only [checkSlabBoxValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1' := allLt_sound h1
  simp only [decide_eq_true_eq] at h1'
  exact ⟨h1', h2, h3, h4⟩

/-- **Constructive non-emptiness.** A valid slab contains the point
    `lo + θ (hi - lo)` whose sum is `max (∑ lo) sumLo`. -/
theorem exists_inSlab {n : Nat} {s : SlabBox n} (hv : s.Valid) : ∃ c, s.InSlab c := by
  obtain ⟨hlh, hss, hloS, hShi⟩ := hv
  have hSLSH : vsum n s.lo ≤ vsum n s.hi := vsum_le hlh
  let SL := vsum n s.lo
  let SH := vsum n s.hi
  let t := max SL s.sumLo
  have ht1 : SL ≤ t := by grind
  have ht2 : s.sumLo ≤ t := by grind
  have ht3 : t ≤ SH := by grind
  have ht4 : t ≤ s.sumHi := by grind
  by_cases hlt : SL < SH
  · let θ := (t - SL) * (SH - SL)⁻¹
    have hinv : (SH - SL) * (SH - SL)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have hinvpos : 0 ≤ (SH - SL)⁻¹ := by have := Rat.inv_pos.mpr (show 0 < SH - SL by grind); grind
    have hθ0 : 0 ≤ θ := Rat.mul_nonneg (by grind) hinvpos
    have hθ1 : θ ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right (show t - SL ≤ SH - SL by grind) hinvpos
      grind
    have hθS : θ * (SH - SL) = t - SL := by
      show (t - SL) * (SH - SL)⁻¹ * (SH - SL) = t - SL
      rw [Rat.mul_assoc, Rat.mul_comm (SH - SL)⁻¹, hinv]; grind
    refine ⟨fun i => s.lo i + θ * (s.hi i - s.lo i), ?_, ?_⟩
    · intro i hi
      have hd : 0 ≤ s.hi i - s.lo i := by have := hlh i hi; grind
      have a1 := Rat.mul_nonneg hθ0 hd
      have a2 := Rat.mul_le_mul_of_nonneg_right hθ1 hd
      constructor <;> grind
    · have e : vsum n (fun i => s.lo i + θ * (s.hi i - s.lo i)) = SL + θ * (SH - SL) := by
        rw [vsum_add, vsum_smul, vsum_sub]
      rw [e, hθS]
      constructor <;> grind
  · refine ⟨s.lo, fun i hi => ⟨by grind, hlh i hi⟩, ?_, ?_⟩ <;> grind

/-! ## Universal signed Lagrangian dual bound -/

/-- `max_{c ∈ box} ∑ k i * c i`, attained coordinatewise. -/
def boxUpper (n : Nat) (k : Nat → Rat) (s : SlabBox n) : Rat :=
  vsum n (fun i => if 0 ≤ k i then k i * s.hi i else k i * s.lo i)

/-- Dual value at multiplier `l` on the sum constraint. -/
def slabCand (n : Nat) (k : Nat → Rat) (s : SlabBox n) (l : Rat) : Rat :=
  (if 0 ≤ l then l * s.sumHi else l * s.sumLo) + boxUpper n (fun i => k i - l) s

/-- Signed Lagrangian dual bound: the least dual value over `λ ∈ {0} ∪ {k i | i < n}`. -/
def slabUpper (n : Nat) (k : Nat → Rat) (s : SlabBox n) : Rat :=
  (List.range n).foldl (fun acc i => min acc (slabCand n k s (k i))) (slabCand n k s 0)

def slabLower (n : Nat) (k : Nat → Rat) (s : SlabBox n) : Rat :=
  -slabUpper n (fun i => -k i) s

theorem le_foldl_min {v init : Rat} {f : Nat → Rat} :
    ∀ (l : List Nat), v ≤ init → (∀ i ∈ l, v ≤ f i) →
      v ≤ l.foldl (fun acc i => min acc (f i)) init
  | [], h, _ => h
  | i :: l, h, hf => by
      simp only [List.foldl]
      exact le_foldl_min l (by have := hf i (by simp); grind) (fun j hj => hf j (by simp [hj]))

theorem mul_le_ite_upper {d c lo hi : Rat} (h1 : lo ≤ c) (h2 : c ≤ hi) :
    d * c ≤ (if 0 ≤ d then d * hi else d * lo) := by
  split
  · exact Rat.mul_le_mul_of_nonneg_left h2 (by grind)
  · have := Rat.mul_le_mul_of_nonneg_left h1 (show 0 ≤ -d by grind); grind

theorem ite_lower_le_mul {d c lo hi : Rat} (h1 : lo ≤ c) (h2 : c ≤ hi) :
    (if 0 ≤ d then d * lo else d * hi) ≤ d * c := by
  split
  · exact Rat.mul_le_mul_of_nonneg_left h1 (by grind)
  · have := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ -d by grind); grind

theorem eval_le_slabCand {n : Nat} (k : Nat → Rat) {s : SlabBox n} {c : Nat → Rat}
    (h : s.InSlab c) (l : Rat) : vsum n (fun i => k i * c i) ≤ slabCand n k s l := by
  have split : vsum n (fun i => k i * c i) = l * vsum n c + vsum n (fun i => (k i - l) * c i) := by
    rw [← vsum_smul, ← vsum_add]; exact vsum_congr (fun i _ => by grind)
  have hb : vsum n (fun i => (k i - l) * c i) ≤ boxUpper n (fun i => k i - l) s :=
    vsum_le (fun i hi => mul_le_ite_upper (h.1 i hi).1 (h.1 i hi).2)
  have hl : l * vsum n c ≤ (if 0 ≤ l then l * s.sumHi else l * s.sumLo) := mul_le_ite_upper h.2.1 h.2.2
  unfold slabCand; rw [split]; grind

/-- **Soundness of `slabUpper`** for every coefficient vector `k`. -/
theorem eval_le_slabUpper {n : Nat} (k : Nat → Rat) {s : SlabBox n} {c : Nat → Rat}
    (h : s.InSlab c) : vsum n (fun i => k i * c i) ≤ slabUpper n k s :=
  le_foldl_min _ (eval_le_slabCand k h 0) (fun i _ => eval_le_slabCand k h (k i))

/-- **Soundness of `slabLower`** for every coefficient vector `k`. -/
theorem slabLower_le_eval {n : Nat} (k : Nat → Rat) {s : SlabBox n} {c : Nat → Rat}
    (h : s.InSlab c) : slabLower n k s ≤ vsum n (fun i => k i * c i) := by
  have h1 := eval_le_slabUpper (fun i => -k i) h
  have e : vsum n (fun i => -k i * c i) = -vsum n (fun i => k i * c i) := by
    rw [← vsum_neg]; exact vsum_congr (fun i _ => by grind)
  unfold slabLower; grind

/-! ## Mass boxes: ratio clearing -/

def lowerTerm (d lo hi : Rat) : Rat := if 0 ≤ d then d * lo else d * hi
def upperTerm (d lo hi : Rat) : Rat := if 0 ≤ d then d * hi else d * lo

/-- Masses inside an interval box with a positive total. -/
def InMassBox (n : Nat) (lo hi m : Nat → Rat) : Prop :=
  (∀ j < n, lo j ≤ m j ∧ m j ≤ hi j) ∧ 0 < vsum n m

theorem slab_le_div_of_mul_le {A c S : Rat} (hS : 0 < S) (h : c * S ≤ A) : c ≤ A / S := by
  have hinv : 0 ≤ S⁻¹ := by have := Rat.inv_pos.mpr hS; grind
  have hm := Rat.mul_le_mul_of_nonneg_right h hinv
  have hc : S * S⁻¹ = 1 := Rat.mul_inv_cancel S (by grind)
  rw [Rat.div_def]; grind

theorem slab_div_le_of_le_mul {A c S : Rat} (hS : 0 < S) (h : A ≤ c * S) : A / S ≤ c := by
  have hinv : 0 ≤ S⁻¹ := by have := Rat.inv_pos.mpr hS; grind
  have hm := Rat.mul_le_mul_of_nonneg_right h hinv
  have hc : S * S⁻¹ = 1 := Rat.mul_inv_cancel S (by grind)
  rw [Rat.div_def]; grind

theorem vsum_sub_rhs_mul (n : Nat) (a m : Nat → Rat) (rhs : Rat) :
    vsum n (fun j => (a j - rhs) * m j) = vsum n (fun j => a j * m j) - rhs * vsum n m := by
  rw [← vsum_smul, ← vsum_sub]; exact vsum_congr (fun j _ => by grind)

/-- **Ratio clearing (lower bound).** If the worst case of `∑ (a j - rhs) m j` over the box is
    nonnegative, then `rhs ≤ ∑ a j m j / ∑ m j` for every mass vector in the box. -/
theorem massBox_ratio_ge {n : Nat} {lo hi m a : Nat → Rat} {rhs : Rat}
    (hm : InMassBox n lo hi m)
    (hc : 0 ≤ vsum n (fun j => lowerTerm (a j - rhs) (lo j) (hi j))) :
    rhs ≤ vsum n (fun j => a j * m j) / vsum n m := by
  have hle : vsum n (fun j => lowerTerm (a j - rhs) (lo j) (hi j)) ≤
      vsum n (fun j => (a j - rhs) * m j) :=
    vsum_le (fun j hj => by unfold lowerTerm; exact ite_lower_le_mul (hm.1 j hj).1 (hm.1 j hj).2)
  have e := vsum_sub_rhs_mul n a m rhs
  exact slab_le_div_of_mul_le hm.2 (by grind)

/-- **Ratio clearing (upper bound).** -/
theorem massBox_ratio_le {n : Nat} {lo hi m a : Nat → Rat} {rhs : Rat}
    (hm : InMassBox n lo hi m)
    (hc : vsum n (fun j => upperTerm (a j - rhs) (lo j) (hi j)) ≤ 0) :
    vsum n (fun j => a j * m j) / vsum n m ≤ rhs := by
  have hle : vsum n (fun j => (a j - rhs) * m j) ≤
      vsum n (fun j => upperTerm (a j - rhs) (lo j) (hi j)) :=
    vsum_le (fun j hj => by unfold upperTerm; exact mul_le_ite_upper (hm.1 j hj).1 (hm.1 j hj).2)
  have e := vsum_sub_rhs_mul n a m rhs
  exact slab_div_le_of_le_mul hm.2 (by grind)

/-! ## Symmetric scale tolerances -/

theorem lowerTerm_sym (d x τ : Rat) : lowerTerm d (x - τ) (x + τ) = d * x - qabs d * τ := by
  unfold lowerTerm qabs; split <;> grind

theorem upperTerm_sym (d x τ : Rat) : upperTerm d (x - τ) (x + τ) = d * x + qabs d * τ := by
  unfold upperTerm qabs; split <;> grind

/-- Weighed masses within `±τ` of targets summing to 1 have a positive total when `∑ τ < 1`. -/
theorem symMassBox_sum_pos {n : Nat} {x τ m : Nat → Rat} (hx : vsum n x = 1) (hτ : vsum n τ < 1)
    (hm : ∀ j < n, x j - τ j ≤ m j) : 0 < vsum n m := by
  have h := vsum_le hm
  rw [vsum_sub] at h; grind

/-- **Symmetric scale tolerance (lower bound).** Targets `x` with `∑ x = 1`, weighings
    `m j ∈ [x j - τ j, x j + τ j]`, `∑ τ < 1`: if `rhs + ∑ |a j - rhs| τ j ≤ ∑ a j x j`, then
    the realized ratio `∑ a j m j / ∑ m j` is at least `rhs`. -/
theorem symMassBox_ratio_ge {n : Nat} {x τ m a : Nat → Rat} {rhs : Rat}
    (hx : vsum n x = 1) (hτ : vsum n τ < 1) (hm : ∀ j < n, x j - τ j ≤ m j ∧ m j ≤ x j + τ j)
    (hshift : rhs + vsum n (fun j => qabs (a j - rhs) * τ j) ≤ vsum n (fun j => a j * x j)) :
    rhs ≤ vsum n (fun j => a j * m j) / vsum n m := by
  have hpos := symMassBox_sum_pos hx hτ (fun j hj => (hm j hj).1)
  apply massBox_ratio_ge (lo := fun j => x j - τ j) (hi := fun j => x j + τ j) ⟨hm, hpos⟩
  have e : vsum n (fun j => lowerTerm (a j - rhs) (x j - τ j) (x j + τ j)) =
      vsum n (fun j => (a j - rhs) * x j) - vsum n (fun j => qabs (a j - rhs) * τ j) := by
    rw [← vsum_sub]; exact vsum_congr (fun j _ => lowerTerm_sym _ _ _)
  rw [e, vsum_sub_rhs_mul, hx]; grind

/-- **Symmetric scale tolerance (upper bound).** -/
theorem symMassBox_ratio_le {n : Nat} {x τ m a : Nat → Rat} {rhs : Rat}
    (hx : vsum n x = 1) (hτ : vsum n τ < 1) (hm : ∀ j < n, x j - τ j ≤ m j ∧ m j ≤ x j + τ j)
    (hshift : vsum n (fun j => a j * x j) + vsum n (fun j => qabs (a j - rhs) * τ j) ≤ rhs) :
    vsum n (fun j => a j * m j) / vsum n m ≤ rhs := by
  have hpos := symMassBox_sum_pos hx hτ (fun j hj => (hm j hj).1)
  apply massBox_ratio_le (lo := fun j => x j - τ j) (hi := fun j => x j + τ j) ⟨hm, hpos⟩
  have e : vsum n (fun j => upperTerm (a j - rhs) (x j - τ j) (x j + τ j)) =
      vsum n (fun j => (a j - rhs) * x j) + vsum n (fun j => qabs (a j - rhs) * τ j) := by
    rw [← vsum_add]; exact vsum_congr (fun j _ => upperTerm_sym _ _ _)
  rw [e, vsum_sub_rhs_mul, hx]; grind

end RobustFormulation
