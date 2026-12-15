import RobustFormulation.SlabCore
import RobustFormulation.Checker

/-!
# FDA dairy standardization, 21 CFR 131.110 (SPEC.md §9, Phase 6)

A second product category on the untouched, category-agnostic `SlabCore`. This module imports
only `SlabCore` and `Checker` (for `Interval`, `Verdict`, the certificate checkers and
`checkUnitInterval`) and never refers to the sausage types.

* Each stream (raw milk, skim, cream, condensed skim, dry whole milk, NFDM, added water) has COA
  intervals for milkfat, milk solids not fat (MSNF) and water, and every lot closes exactly:
  `fat + msnf + water = 1`. That is `SlabCore.SlabBox 3` with `sumLo = sumHi = 1`; bounds come
  from `SlabCore.slabUpper 3` / `slabLower 3`. `dBoxUpper` / `dBoxLower` give the independent-box
  bounds for comparison.
* `dairyRowWith`: the 10-row canonical LP (rows 0–1 weights, 2 added water, 3 raw-milk floor,
  4 NFDM ceiling, 5–6 milkfat band, 7 MSNF floor, 8–9 total-solids band).
* Coriolis silo metering (`DairyScaleSpec`) and 1 kg-grid silo batch sheets, with Phase 5 Gate 3
  input validation built in from day 1.
* Three verification tiers for silo sheets (Phase 6 Gate 3, P6-01/P6-05a): generic
  `evaluateDairyBatch` (any limits, scale, split lots); designated `evaluateDesignatedDairyBatch`
  (bound to `defaultDairyLimits`, `defaultDairyScale`, the canonical role order, distinct trimmed
  names, the 1 kg grid and the closed NFDM chute); and the frozen benchmark wrapper
  `evaluateFrozenDairySiloSheet` in `Phase6Witnesses` (also bound to `streams5`).

**Trusted computing base (outside what is proved here).** Supplier stream identity and origin
(that a lot tagged cream really is cream from a permitted dairy source, 21 CFR 131.110(a)) and
honest, calibrated COA intervals are trusted inputs; `checkDairyRolePlausible` only rejects
metadata that contradicts 21 CFR 131.125(a). Analytical lab variance and AOAC methods (131.110(d))
are excluded. The 1 kg setpoint grid is a sheet property: real flow-meter delivery accuracy,
density / temperature conversion and calibration drift outside the declared `± B τ j` box are
not modeled (P6-05b). Soundness covers the silo composition, not the finished packaged milk.

Names carry a `dairy` / `d` prefix so the module coexists with the sausage namespace.
-/

namespace RobustFormulation

/-! ## Domain types -/

inductive DairyRole where
  | rawMilk
  | skimMilk
  | cream
  | condensedSkim
  | dryWholeMilk
  | nfdm
  | addedWater
  deriving Repr, DecidableEq, BEq

structure DairyStream where
  name : String
  role : DairyRole
  fat : Interval
  msnf : Interval
  water : Interval
  costPerKg : Rat
  deriving Repr, DecidableEq

structure DairyComp where
  fat : Rat
  msnf : Rat
  water : Rat
  deriving Repr, DecidableEq

/-- Finished-milk composition limits (all fractions of the batch mass). -/
structure DairyLimits where
  minFat : Rat
  maxFat : Rat
  minMSNF : Rat
  minTotalSolids : Rat
  maxTotalSolids : Rat
  minRawMilk : Rat
  maxNFDM : Rat
  deriving Repr, DecidableEq

/-- Modeled baseline limits.

    **Statutory (21 CFR 131.110(a)):** milkfat `≥ 3.25%` (`minFat = 13/400`), milk solids not fat
    `≥ 8.25%` (`minMSNF = 33/400`), and standardization only with the permitted streams, so no
    added water (`addedWater = 0`, row 2).

    **House specifications (not CFR):** milkfat giveaway ceiling `≤ 3.75%` (`maxFat`), total milk
    solids `fat + msnf ∈ [12.00%, 12.90%]` (`minTotalSolids`, `maxTotalSolids`), whole-milk base
    `rawMilk ≥ 50%` (`minRawMilk`) and powder dispersion `nfdm ≤ 3%` (`maxNFDM`).

    **Excluded (outside the trusted base):** pasteurization / ultrapasteurization (131.110(a),
    PMO), optional vitamin A and D (131.110(b)), characterizing flavoring ingredients
    (131.110(c)), AOAC methods of analysis (131.110(d)) and labeling (131.110(e)). -/
def defaultDairyLimits : DairyLimits :=
  { minFat := 13/400, maxFat := 3/80, minMSNF := 33/400, minTotalSolids := 3/25,
    maxTotalSolids := 129/1000, minRawMilk := 1/2, maxNFDM := 3/100 }

abbrev DairyBlend := List (DairyStream × Rat)

/-! ## The equality slab `SlabBox 3` -/

def DairyStream.loVec (s : DairyStream) : Nat → Rat
  | 0 => s.fat.lo
  | 1 => s.msnf.lo
  | 2 => s.water.lo
  | _ => 0

def DairyStream.hiVec (s : DairyStream) : Nat → Rat
  | 0 => s.fat.hi
  | 1 => s.msnf.hi
  | 2 => s.water.hi
  | _ => 0

/-- `[fat, msnf, water]` COA box with exact mass closure `∑ = 1`. -/
def DairyStream.toSlabBox (s : DairyStream) : SlabBox 3 := ⟨s.loVec, s.hiVec, 1, 1⟩

def DairyComp.toVec (c : DairyComp) : Nat → Rat
  | 0 => c.fat
  | 1 => c.msnf
  | 2 => c.water
  | _ => 0

def DairyComp.InDairyBox (c : DairyComp) (s : DairyStream) : Prop :=
  inInterval c.fat s.fat ∧ inInterval c.msnf s.msnf ∧ inInterval c.water s.water

def DairyComp.InDairySlab (c : DairyComp) (s : DairyStream) : Prop :=
  inInterval c.fat s.fat ∧ inInterval c.msnf s.msnf ∧ inInterval c.water s.water ∧
    c.fat + c.msnf + c.water = 1

theorem DairyComp.InDairySlab.box {c : DairyComp} {s : DairyStream} (h : c.InDairySlab s) :
    c.InDairyBox s := ⟨h.1, h.2.1, h.2.2.1⟩

theorem vsum_three (f : Nat → Rat) : vsum 3 f = f 0 + f 1 + f 2 := by
  simp only [vsum]; grind

theorem DairyComp.vec_bounds {c : DairyComp} {s : DairyStream} (h : c.InDairyBox s) :
    ∀ i < 3, s.toSlabBox.lo i ≤ c.toVec i ∧ c.toVec i ≤ s.toSlabBox.hi i := by
  obtain ⟨⟨f1, f2⟩, ⟨m1, m2⟩, ⟨w1, w2⟩⟩ := h
  intro i hi
  match i, hi with
  | 0, _ => exact ⟨f1, f2⟩
  | 1, _ => exact ⟨m1, m2⟩
  | 2, _ => exact ⟨w1, w2⟩
  | n + 3, h => exact absurd h (by omega)

theorem DairyComp.inSlab_of {c : DairyComp} {s : DairyStream} (h : c.InDairySlab s) :
    s.toSlabBox.InSlab c.toVec := by
  refine ⟨DairyComp.vec_bounds h.box, ?_, ?_⟩ <;>
    simp only [DairyStream.toSlabBox, vsum_three, DairyComp.toVec] <;> grind [h.2.2.2]

/-- A linear functional on `(fat, msnf, water)`. -/
structure DairyLinCoeff where
  f : Rat
  m : Rat
  w : Rat
  deriving Repr

def DairyLinCoeff.eval (k : DairyLinCoeff) (c : DairyComp) : Rat :=
  k.f * c.fat + k.m * c.msnf + k.w * c.water

def DairyLinCoeff.toVec (k : DairyLinCoeff) : Nat → Rat
  | 0 => k.f
  | 1 => k.m
  | 2 => k.w
  | _ => 0

theorem DairyLinCoeff.eval_eq_vsum (k : DairyLinCoeff) (c : DairyComp) :
    k.eval c = vsum 3 (fun i => k.toVec i * c.toVec i) := by
  rw [vsum_three]; simp only [DairyLinCoeff.eval, DairyLinCoeff.toVec, DairyComp.toVec]

/-- Exact equality-slab upper bound (`SlabCore.slabUpper 3`). -/
def DairyLinCoeff.dSlabUpper (k : DairyLinCoeff) (s : DairyStream) : Rat :=
  slabUpper 3 k.toVec s.toSlabBox

def DairyLinCoeff.dSlabLower (k : DairyLinCoeff) (s : DairyStream) : Rat :=
  slabLower 3 k.toVec s.toSlabBox

/-- Independent-box upper bound (ignores mass closure). -/
def DairyLinCoeff.dBoxUpper (k : DairyLinCoeff) (s : DairyStream) : Rat :=
  boxUpper 3 k.toVec s.toSlabBox

def DairyLinCoeff.dBoxLower (k : DairyLinCoeff) (s : DairyStream) : Rat :=
  -boxUpper 3 (fun i => -k.toVec i) s.toSlabBox

theorem dEval_le_slabUpper (k : DairyLinCoeff) {c : DairyComp} {s : DairyStream}
    (h : c.InDairySlab s) : k.eval c ≤ k.dSlabUpper s := by
  rw [k.eval_eq_vsum]; exact eval_le_slabUpper _ (DairyComp.inSlab_of h)

theorem dSlabLower_le_eval (k : DairyLinCoeff) {c : DairyComp} {s : DairyStream}
    (h : c.InDairySlab s) : k.dSlabLower s ≤ k.eval c := by
  rw [k.eval_eq_vsum]; exact slabLower_le_eval _ (DairyComp.inSlab_of h)

theorem boxUpper_bound (n : Nat) (k : Nat → Rat) (s : SlabBox n) (c : Nat → Rat)
    (h : ∀ i < n, s.lo i ≤ c i ∧ c i ≤ s.hi i) : vsum n (fun i => k i * c i) ≤ boxUpper n k s :=
  vsum_le (fun i hi => mul_le_ite_upper (h i hi).1 (h i hi).2)

theorem dEval_le_boxUpper (k : DairyLinCoeff) {c : DairyComp} {s : DairyStream}
    (h : c.InDairyBox s) : k.eval c ≤ k.dBoxUpper s := by
  rw [k.eval_eq_vsum]; exact boxUpper_bound 3 _ _ _ (DairyComp.vec_bounds h)

theorem dBoxLower_le_eval (k : DairyLinCoeff) {c : DairyComp} {s : DairyStream}
    (h : c.InDairyBox s) : k.dBoxLower s ≤ k.eval c := by
  have h1 := boxUpper_bound 3 (fun i => -k.toVec i) s.toSlabBox c.toVec (DairyComp.vec_bounds h)
  have e : vsum 3 (fun i => -k.toVec i * c.toVec i) = -vsum 3 (fun i => k.toVec i * c.toVec i) := by
    rw [← vsum_neg]; exact vsum_congr (fun i _ => by grind)
  rw [e] at h1
  simp only [DairyLinCoeff.dBoxLower]; rw [k.eval_eq_vsum]; grind

def dairyFatK : DairyLinCoeff := ⟨1, 0, 0⟩
def dairyMsnfK : DairyLinCoeff := ⟨0, 1, 0⟩
/-- Total milk solids `fat + msnf` (`= 1 - water` on the slab). -/
def dairyTsK : DairyLinCoeff := ⟨1, 1, 0⟩

/-! ## Blend sums and realizations -/

def dLinSum (g : DairyStream → Rat) : DairyBlend → Rat
  | [] => 0
  | (s, x) :: ls => x * g s + dLinSum g ls

def dairyRoleInd (r : DairyRole) (s : DairyStream) : Rat := if s.role = r then 1 else 0

def dairyWeightSum (b : DairyBlend) : Rat := dLinSum (fun _ => 1) b

def dairyRoleSum (r : DairyRole) (b : DairyBlend) : Rat := dLinSum (dairyRoleInd r) b

def DairyWeightsNonneg (b : DairyBlend) : Prop := ∀ l ∈ b, 0 ≤ l.2

def dRealSum (k : DairyLinCoeff) : DairyBlend → List DairyComp → Rat
  | (_, x) :: ls, c :: cs => x * k.eval c + dRealSum k ls cs
  | _, _ => 0

/-- Lot-by-lot realization under a per-stream predicate. -/
def RealizesWith (P : DairyComp → DairyStream → Prop) : DairyBlend → List DairyComp → Prop
  | [], [] => True
  | l :: ls, c :: cs => P c l.1 ∧ RealizesWith P ls cs
  | _, _ => False

/-- Every lot is mass-closed inside its COA box. -/
def RealizesDairy (b : DairyBlend) (r : List DairyComp) : Prop :=
  RealizesWith DairyComp.InDairySlab b r

/-- Every lot is inside its COA box (mass closure ignored). -/
def RealizesDairyBox (b : DairyBlend) (r : List DairyComp) : Prop :=
  RealizesWith DairyComp.InDairyBox b r

theorem dLinSum_neg (g : DairyStream → Rat) (b : DairyBlend) :
    dLinSum (fun s => -g s) b = -dLinSum g b := by
  induction b with
  | nil => simp only [dLinSum]; grind
  | cons l ls ih => obtain ⟨s, x⟩ := l; simp only [dLinSum]; rw [ih]; grind

theorem dairyWeights_cons {s : DairyStream} {x : Rat} {ls : DairyBlend}
    (hw : DairyWeightsNonneg ((s, x) :: ls)) : 0 ≤ x ∧ DairyWeightsNonneg ls :=
  ⟨hw (s, x) (by simp), fun l hl => hw l (by simp [hl])⟩

theorem dLinSum_nonneg {g : DairyStream → Rat} (hg : ∀ s, 0 ≤ g s) :
    ∀ (b : DairyBlend), DairyWeightsNonneg b → 0 ≤ dLinSum g b
  | [], _ => by simp only [dLinSum]; grind
  | (s, x) :: ls, hw => by
      obtain ⟨hx, hls⟩ := dairyWeights_cons hw
      have ih := dLinSum_nonneg hg ls hls
      have := Rat.mul_nonneg hx (hg s)
      simp only [dLinSum]; grind

theorem dRealSum_le_dLinSum {P : DairyComp → DairyStream → Prop} {k : DairyLinCoeff}
    {U : DairyStream → Rat} (hU : ∀ s c, P c s → k.eval c ≤ U s) :
    ∀ (b : DairyBlend) (r : List DairyComp), DairyWeightsNonneg b → RealizesWith P b r →
      dRealSum k b r ≤ dLinSum U b
  | [], [], _, _ => by simp only [dRealSum, dLinSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesWith] at hr
  | _ :: _, [], _, hr => by simp [RealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := dairyWeights_cons hw
      have ih := dRealSum_le_dLinSum hU ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left (hU s c hr.1) hx
      simp only [dRealSum, dLinSum]; grind

theorem dLinSum_le_dRealSum {P : DairyComp → DairyStream → Prop} {k : DairyLinCoeff}
    {L : DairyStream → Rat} (hL : ∀ s c, P c s → L s ≤ k.eval c) :
    ∀ (b : DairyBlend) (r : List DairyComp), DairyWeightsNonneg b → RealizesWith P b r →
      dLinSum L b ≤ dRealSum k b r
  | [], [], _, _ => by simp only [dRealSum, dLinSum]; grind
  | [], _ :: _, _, hr => by simp [RealizesWith] at hr
  | _ :: _, [], _, hr => by simp [RealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr => by
      obtain ⟨hx, hls⟩ := dairyWeights_cons hw
      have ih := dLinSum_le_dRealSum hL ls cs hls hr.2
      have h1 := Rat.mul_le_mul_of_nonneg_left (hL s c hr.1) hx
      simp only [dRealSum, dLinSum]; grind

/-! ## Compliance -/

/-- Finished-milk compliance of blend `b` realized by lots `r` (limits `lim`). -/
def DairyCompliant (lim : DairyLimits) (b : DairyBlend) (r : List DairyComp) : Prop :=
  DairyWeightsNonneg b ∧ dairyWeightSum b = 1 ∧ dairyRoleSum .addedWater b = 0 ∧
  lim.minRawMilk ≤ dairyRoleSum .rawMilk b ∧ dairyRoleSum .nfdm b ≤ lim.maxNFDM ∧
  lim.minFat ≤ dRealSum dairyFatK b r ∧ dRealSum dairyFatK b r ≤ lim.maxFat ∧
  lim.minMSNF ≤ dRealSum dairyMsnfK b r ∧
  lim.minTotalSolids ≤ dRealSum dairyTsK b r ∧ dRealSum dairyTsK b r ≤ lim.maxTotalSolids

/-- Compliance for every mass-closed realization in the COA boxes. -/
def DairySlabCompliant (lim : DairyLimits) (b : DairyBlend) : Prop :=
  ∀ r, RealizesDairy b r → DairyCompliant lim b r

/-- Compliance for every realization in the COA boxes, mass closure ignored. -/
def DairyBoxCompliant (lim : DairyLimits) (b : DairyBlend) : Prop :=
  ∀ r, RealizesDairyBox b r → DairyCompliant lim b r

/-! ## The 10 canonical rows -/

def dairyM : Nat := 10

/-- Row `i`: coefficient per stream and right-hand side, `rhs ≤ ∑ x_j a_j`. `U` / `L` are the
    per-stream upper / lower bounds of a linear functional (slab or box). -/
def dairyRowWith (U L : DairyLinCoeff → DairyStream → Rat) (lim : DairyLimits) :
    Nat → (DairyStream → Rat) × Rat
  | 0 => (fun _ => 1, 1)
  | 1 => (fun _ => -1, -1)
  | 2 => (fun s => -dairyRoleInd .addedWater s, 0)
  | 3 => (fun s => dairyRoleInd .rawMilk s, lim.minRawMilk)
  | 4 => (fun s => -dairyRoleInd .nfdm s, -lim.maxNFDM)
  | 5 => (fun s => L dairyFatK s, lim.minFat)
  | 6 => (fun s => -U dairyFatK s, -lim.maxFat)
  | 7 => (fun s => L dairyMsnfK s, lim.minMSNF)
  | 8 => (fun s => L dairyTsK s, lim.minTotalSolids)
  | 9 => (fun s => -U dairyTsK s, -lim.maxTotalSolids)
  | _ => (fun _ => 0, 0)

/-- Equality-slab rows. -/
def dairyRow (lim : DairyLimits) : Nat → (DairyStream → Rat) × Rat :=
  dairyRowWith DairyLinCoeff.dSlabUpper DairyLinCoeff.dSlabLower lim

/-- Independent-box rows. -/
def dairyBoxRow (lim : DairyLimits) : Nat → (DairyStream → Rat) × Rat :=
  dairyRowWith DairyLinCoeff.dBoxUpper DairyLinCoeff.dBoxLower lim

def DairyRowsHoldWith (row : Nat → (DairyStream → Rat) × Rat) (b : DairyBlend) : Prop :=
  ∀ i < dairyM, (row i).2 ≤ dLinSum (row i).1 b

/-- Endpoint conditions: non-negative weights and every row. -/
def DairyEndpointsWith (row : Nat → (DairyStream → Rat) × Rat) (b : DairyBlend) : Prop :=
  DairyWeightsNonneg b ∧ DairyRowsHoldWith row b

def DairySlabEndpoints (lim : DairyLimits) (b : DairyBlend) : Prop :=
  DairyEndpointsWith (dairyRow lim) b

def DairyBoxEndpoints (lim : DairyLimits) (b : DairyBlend) : Prop :=
  DairyEndpointsWith (dairyBoxRow lim) b

theorem dairyCompliant_of_rows {U L : DairyLinCoeff → DairyStream → Rat} {lim : DairyLimits}
    {b : DairyBlend} {r : List DairyComp} (hw : DairyWeightsNonneg b)
    (hU : ∀ k, dRealSum k b r ≤ dLinSum (U k) b) (hL : ∀ k, dLinSum (L k) b ≤ dRealSum k b r)
    (h : DairyRowsHoldWith (dairyRowWith U L lim) b) : DairyCompliant lim b r := by
  have r0 := h 0 (by decide); have r1 := h 1 (by decide); have r2 := h 2 (by decide)
  have r3 := h 3 (by decide); have r4 := h 4 (by decide); have r5 := h 5 (by decide)
  have r6 := h 6 (by decide); have r7 := h 7 (by decide); have r8 := h 8 (by decide)
  have r9 := h 9 (by decide)
  simp only [dairyRowWith, dLinSum_neg] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r9
  have haw : 0 ≤ dairyRoleSum .addedWater b :=
    dLinSum_nonneg (fun s => by unfold dairyRoleInd; split <;> grind) b hw
  have f1 := hL dairyFatK; have f2 := hU dairyFatK; have m1 := hL dairyMsnfK
  have t1 := hL dairyTsK; have t2 := hU dairyTsK
  unfold DairyCompliant dairyWeightSum dairyRoleSum at *
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **Equality-slab robustness:** the endpoint conditions imply compliance for every
    mass-closed realization of every lot inside its COA box. -/
theorem dairySlabRobust {lim : DairyLimits} {b : DairyBlend} (h : DairySlabEndpoints lim b) :
    DairySlabCompliant lim b := fun r hr =>
  dairyCompliant_of_rows h.1
    (fun k => dRealSum_le_dLinSum (fun _ _ hc => dEval_le_slabUpper k hc) b r h.1 hr)
    (fun k => dLinSum_le_dRealSum (fun _ _ hc => dSlabLower_le_eval k hc) b r h.1 hr) h.2

/-- **Independent-box robustness** (comparison model). -/
theorem dairyBoxRobust {lim : DairyLimits} {b : DairyBlend} (h : DairyBoxEndpoints lim b) :
    DairyBoxCompliant lim b := fun r hr =>
  dairyCompliant_of_rows h.1
    (fun k => dRealSum_le_dLinSum (fun _ _ hc => dEval_le_boxUpper k hc) b r h.1 hr)
    (fun k => dLinSum_le_dRealSum (fun _ _ hc => dBoxLower_le_eval k hc) b r h.1 hr) h.2

/-! ## Day-1 input validation -/

/-- All seven limits in `[0, 1]`, `minFat ≤ maxFat`, `minTotalSolids ≤ maxTotalSolids`. -/
def checkDairyLimitsValid (lim : DairyLimits) : Bool :=
  let unit (v : Rat) : Bool := decide (0 ≤ v) && decide (v ≤ 1)
  unit lim.minFat && unit lim.maxFat && unit lim.minMSNF && unit lim.minTotalSolids &&
  unit lim.maxTotalSolids && unit lim.minRawMilk && unit lim.maxNFDM &&
  decide (lim.minFat ≤ lim.maxFat) && decide (lim.minTotalSolids ≤ lim.maxTotalSolids)

/-- Stream name with leading and trailing ASCII whitespace (`Char.isWhitespace`: space, tab,
    CR, LF) removed, as a character list. `String.trimAscii` is not used because the kernel
    cannot reduce the byte-array string representation; `String.toList` reduces. -/
def dairyTrimName (n : String) : List Char :=
  ((n.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- Role plausibility from the CFR only (P6-02b): nonfat dry milk carries at most 5% moisture
    (21 CFR 131.125(a)); the same ceiling is applied to dry whole milk. No other role gets an
    invented bound; stream origin stays a trusted input. -/
def checkDairyRolePlausible (s : DairyStream) : Bool :=
  match s.role with
  | .nfdm | .dryWholeMilk => decide (s.water.hi ≤ 1/20)
  | _ => true

/-- Non-blank trimmed name, CFR role plausibility, non-negative weight and cost, unit COA
    intervals, and a valid (non-empty) equality slab. -/
def checkDairyLineValid (l : DairyStream × Rat) : Bool :=
  dairyTrimName l.1.name != [] && checkDairyRolePlausible l.1 &&
  decide (0 ≤ l.2) && decide (0 ≤ l.1.costPerKg) && checkUnitInterval l.1.fat &&
  checkUnitInterval l.1.msnf && checkUnitInterval l.1.water && checkSlabBoxValid l.1.toSlabBox

def dairySameMeta (a c : DairyStream) : Bool :=
  a.role == c.role && decide (a.fat = c.fat) && decide (a.msnf = c.msnf) &&
  decide (a.water = c.water) && decide (a.costPerKg = c.costPerKg)

/-- Lines sharing a trimmed name agree on role, all intervals and cost (consistent splits
    allowed); `"raw_milk"` and `"raw_milk "` are the same name (P6-07). -/
def checkDairyDuplicatesConsistent (b : DairyBlend) : Bool :=
  b.all fun l1 => b.all fun l2 =>
    dairyTrimName l1.1.name != dairyTrimName l2.1.name || dairySameMeta l1.1 l2.1

def checkDairyBlendValid (lim : DairyLimits) (b : DairyBlend) : Bool :=
  checkDairyLimitsValid lim && b.all checkDairyLineValid && checkDairyDuplicatesConsistent b &&
  decide (dairyWeightSum b = 1)

theorem checkDairyBlendValid_weights {lim : DairyLimits} {b : DairyBlend}
    (h : checkDairyBlendValid lim b = true) : DairyWeightsNonneg b ∧ dairyWeightSum b = 1 := by
  simp only [checkDairyBlendValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun l hl => ?_, h.2⟩
  have := h.1.1.2 l hl
  simp only [checkDairyLineValid, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.2

def dairyCompOfVec (v : Nat → Rat) : DairyComp := ⟨v 0, v 1, v 2⟩

theorem inDairySlab_of_inSlab {s : DairyStream} {v : Nat → Rat} (h : s.toSlabBox.InSlab v) :
    (dairyCompOfVec v).InDairySlab s := by
  obtain ⟨hb, hl, hh⟩ := h
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  simp only [DairyStream.toSlabBox, DairyStream.loVec, DairyStream.hiVec, vsum_three] at h0 h1 h2 hl hh
  exact ⟨h0, h1, h2, by simp only [dairyCompOfVec]; grind⟩

/-- **Non-vacuity:** every line of a valid dairy blend has a mass-closed realization in its
    COA box (`SlabCore.exists_inSlab`). -/
theorem checkDairyBlendValid_nonempty {lim : DairyLimits} {b : DairyBlend}
    (h : checkDairyBlendValid lim b = true) : ∀ l ∈ b, ∃ c : DairyComp, c.InDairySlab l.1 := by
  simp only [checkDairyBlendValid, Bool.and_eq_true, List.all_eq_true] at h
  intro l hl
  have hv := h.1.1.2 l hl
  simp only [checkDairyLineValid, Bool.and_eq_true] at hv
  obtain ⟨v, hvs⟩ := exists_inSlab (checkSlabBoxValid_sound hv.2)
  exact ⟨dairyCompOfVec v, inDairySlab_of_inSlab hvs⟩

/-! ## Checkers and verdicts -/

def checkDairyRowsWith (row : Nat → (DairyStream → Rat) × Rat) (b : DairyBlend) : Bool :=
  allLt dairyM (fun i => decide ((row i).2 ≤ dLinSum (row i).1 b))

theorem checkDairyRowsWith_sound {row : Nat → (DairyStream → Rat) × Rat} {b : DairyBlend}
    (h : checkDairyRowsWith row b = true) : DairyRowsHoldWith row b := by
  intro i hi
  have := allLt_sound h i hi
  simpa using this

def checkDairySlabRobust (lim : DairyLimits) (b : DairyBlend) : Bool :=
  checkDairyBlendValid lim b && checkDairyRowsWith (dairyRow lim) b

def checkDairyBoxRobust (lim : DairyLimits) (b : DairyBlend) : Bool :=
  checkDairyBlendValid lim b && checkDairyRowsWith (dairyBoxRow lim) b

theorem checkDairySlabRobust_endpoints {lim : DairyLimits} {b : DairyBlend}
    (h : checkDairySlabRobust lim b = true) : DairySlabEndpoints lim b := by
  simp only [checkDairySlabRobust, Bool.and_eq_true] at h
  exact ⟨(checkDairyBlendValid_weights h.1).1, checkDairyRowsWith_sound h.2⟩

theorem checkDairySlabRobust_sound {lim : DairyLimits} {b : DairyBlend}
    (h : checkDairySlabRobust lim b = true) : DairySlabCompliant lim b :=
  dairySlabRobust (checkDairySlabRobust_endpoints h)

theorem checkDairyBoxRobust_sound {lim : DairyLimits} {b : DairyBlend}
    (h : checkDairyBoxRobust lim b = true) : DairyBoxCompliant lim b := by
  simp only [checkDairyBoxRobust, Bool.and_eq_true] at h
  exact dairyBoxRobust ⟨(checkDairyBlendValid_weights h.1).1, checkDairyRowsWith_sound h.2⟩

def evaluateDairy (lim : DairyLimits) (b : DairyBlend) : Verdict :=
  if checkDairyBlendValid lim b = false then .invalid
  else if checkDairySlabRobust lim b = true then .verified
  else .indeterminate

def evaluateDairyBox (lim : DairyLimits) (b : DairyBlend) : Verdict :=
  if checkDairyBlendValid lim b = false then .invalid
  else if checkDairyBoxRobust lim b = true then .verified
  else .indeterminate

theorem evaluateDairy_verified_sound {lim : DairyLimits} {b : DairyBlend}
    (h : evaluateDairy lim b = .verified) : DairySlabCompliant lim b := by
  apply checkDairySlabRobust_sound
  unfold evaluateDairy at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateDairyBox_verified_sound {lim : DairyLimits} {b : DairyBlend}
    (h : evaluateDairyBox lim b = .verified) : DairyBoxCompliant lim b := by
  apply checkDairyBoxRobust_sound
  unfold evaluateDairyBox at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateDairy_ne_infeasible (lim : DairyLimits) (b : DairyBlend) :
    evaluateDairy lim b ≠ .infeasible := by
  unfold evaluateDairy
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-- Dairy check bound to the frozen `defaultDairyLimits`. -/
def checkFrozenDairyBenchmark (b : DairyBlend) : Bool := checkDairySlabRobust defaultDairyLimits b

/-- Dairy verdict bound to the frozen `defaultDairyLimits`. -/
def evaluateFrozenDairyBenchmark (b : DairyBlend) : Verdict := evaluateDairy defaultDairyLimits b

theorem checkFrozenDairyBenchmark_sound (b : DairyBlend) :
    checkFrozenDairyBenchmark b = true → DairySlabCompliant defaultDairyLimits b :=
  fun h => checkDairySlabRobust_sound h

theorem evaluateFrozenDairyBenchmark_verified_sound (b : DairyBlend) :
    evaluateFrozenDairyBenchmark b = .verified → DairySlabCompliant defaultDairyLimits b :=
  fun h => evaluateDairy_verified_sound h

/-! ## Vector form -/

def dairyBlendOf : List DairyStream → Vec → DairyBlend
  | [], _ => []
  | s :: ss, x => (s, x 0) :: dairyBlendOf ss (fun j => x (j + 1))

def dRowOf (g : DairyStream → Rat) : List DairyStream → Nat → Rat
  | [], _ => 0
  | s :: _, 0 => g s
  | _ :: ss, j + 1 => dRowOf g ss j

theorem dairyDot_cons (n : Nat) (u v : Vec) :
    dot (n + 1) u v = u 0 * v 0 + dot n (fun j => u (j + 1)) (fun j => v (j + 1)) := by
  induction n with
  | zero => simp only [dot]; grind
  | succ n ih => rw [dot, ih]; simp only [dot]; grind

theorem dairyDot_eq_vsum (n : Nat) (u v : Vec) : dot n u v = vsum n (fun j => u j * v j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, vsum]; rw [ih]

theorem dLinSum_dairyBlendOf (g : DairyStream → Rat) :
    ∀ (ss : List DairyStream) (x : Vec),
      dLinSum g (dairyBlendOf ss x) = dot ss.length (dRowOf g ss) x
  | [], _ => rfl
  | s :: ss, x => by
      rw [List.length_cons, dairyDot_cons]
      simp only [dairyBlendOf, dLinSum, dRowOf]
      rw [dLinSum_dairyBlendOf g ss]
      grind

theorem dairyWeightsNonneg_blendOf :
    ∀ (ss : List DairyStream) (x : Vec), (∀ j < ss.length, 0 ≤ x j) →
      DairyWeightsNonneg (dairyBlendOf ss x)
  | [], _, _ => fun l hl => by simp [dairyBlendOf] at hl
  | s :: ss, x, hx => by
      intro l hl
      simp only [dairyBlendOf, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact hx 0 (by simp)
      · exact dairyWeightsNonneg_blendOf ss _ (fun j hj => hx (j + 1) (by simp; omega)) l hl

theorem nonneg_of_dairyWeightsNonneg :
    ∀ (ss : List DairyStream) (x : Vec), DairyWeightsNonneg (dairyBlendOf ss x) →
      ∀ j < ss.length, 0 ≤ x j
  | [], _, _, _, hj => absurd hj (by simp)
  | s :: _, x, hw, 0, _ => hw (s, x 0) (by simp [dairyBlendOf])
  | _ :: ss, x, hw, j + 1, hj =>
      nonneg_of_dairyWeightsNonneg ss (fun j => x (j + 1))
        (fun l hl => hw l (by simp [dairyBlendOf, hl])) j (by simp at hj; omega)

/-! ## Canonical 10-row LPs and bridges -/

/-- LP data `min c·x, A x ≥ b, x ≥ 0` (a local copy, so this module needs no sausage LP). -/
structure DairyLP where
  m : Nat
  n : Nat
  A : Mat
  b : Vec
  c : Vec

def buildDairyLPWith (row : Nat → (DairyStream → Rat) × Rat) (ss : List DairyStream) : DairyLP :=
  ⟨dairyM, ss.length, fun i j => dRowOf (row i).1 ss j, fun i => (row i).2,
   dRowOf (fun s => s.costPerKg) ss⟩

/-- **Canonical equality-slab dairy LP** (10 rows). -/
def buildDairySlabLP (lim : DairyLimits) (ss : List DairyStream) : DairyLP :=
  buildDairyLPWith (dairyRow lim) ss

/-- **Independent-box dairy LP** (10 rows, comparison model). -/
def buildDairyBoxLP (lim : DairyLimits) (ss : List DairyStream) : DairyLP :=
  buildDairyLPWith (dairyBoxRow lim) ss

def dairyLpCost (ss : List DairyStream) (x : Vec) : Rat :=
  dot ss.length (dRowOf (fun s => s.costPerKg) ss) x

theorem mulVec_buildDairyLPWith (row : Nat → (DairyStream → Rat) × Rat) (ss : List DairyStream)
    (x : Vec) (i : Nat) :
    mulVec (buildDairyLPWith row ss).A (buildDairyLPWith row ss).n x i =
      dLinSum (row i).1 (dairyBlendOf ss x) := by
  rw [dLinSum_dairyBlendOf]; rfl

theorem dairyLPWith_feasible_endpoints {row : Nat → (DairyStream → Rat) × Rat}
    {ss : List DairyStream} {x : Vec}
    (hx : ∀ j < (buildDairyLPWith row ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildDairyLPWith row ss).m,
      (buildDairyLPWith row ss).b i ≤ mulVec (buildDairyLPWith row ss).A (buildDairyLPWith row ss).n x i) :
    DairyEndpointsWith row (dairyBlendOf ss x) :=
  ⟨dairyWeightsNonneg_blendOf ss x hx, fun i hi => by
    have := hAx i hi; rw [mulVec_buildDairyLPWith] at this; exact this⟩

theorem dairyLPWith_of_endpoints {row : Nat → (DairyStream → Rat) × Rat}
    {ss : List DairyStream} {x : Vec} (h : DairyEndpointsWith row (dairyBlendOf ss x)) :
    (∀ j < (buildDairyLPWith row ss).n, 0 ≤ x j) ∧
    ∀ i < (buildDairyLPWith row ss).m,
      (buildDairyLPWith row ss).b i ≤ mulVec (buildDairyLPWith row ss).A (buildDairyLPWith row ss).n x i :=
  ⟨nonneg_of_dairyWeightsNonneg ss x h.1, fun i hi => by
    rw [mulVec_buildDairyLPWith]; exact h.2 i hi⟩

theorem dairyLPWith_farkas_sound {row : Nat → (DairyStream → Rat) × Rat} {ss : List DairyStream}
    {cert : FarkasCert}
    (h : checkFarkasIneq (buildDairyLPWith row ss).m (buildDairyLPWith row ss).n
      (buildDairyLPWith row ss).A (buildDairyLPWith row ss).b cert = true) :
    ∀ x : Vec, ¬ DairyEndpointsWith row (dairyBlendOf ss x) := fun x hE =>
  checkFarkasIneq_sound h ⟨x, dairyLPWith_of_endpoints hE⟩

/-- Slab LP feasibility gives the slab endpoint conditions. -/
theorem dairySlabLP_feasible_endpoints {lim : DairyLimits} {ss : List DairyStream} {x : Vec}
    (hx : ∀ j < (buildDairySlabLP lim ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildDairySlabLP lim ss).m,
      (buildDairySlabLP lim ss).b i ≤ mulVec (buildDairySlabLP lim ss).A (buildDairySlabLP lim ss).n x i) :
    DairySlabEndpoints lim (dairyBlendOf ss x) :=
  dairyLPWith_feasible_endpoints hx hAx

/-- The slab endpoint conditions give slab LP feasibility (converse bridge). -/
theorem dairySlabLP_of_endpoints {lim : DairyLimits} {ss : List DairyStream} {x : Vec}
    (h : DairySlabEndpoints lim (dairyBlendOf ss x)) :
    (∀ j < (buildDairySlabLP lim ss).n, 0 ≤ x j) ∧
    ∀ i < (buildDairySlabLP lim ss).m,
      (buildDairySlabLP lim ss).b i ≤ mulVec (buildDairySlabLP lim ss).A (buildDairySlabLP lim ss).n x i :=
  dairyLPWith_of_endpoints h

theorem dairySlabLP_farkas_sound {lim : DairyLimits} {ss : List DairyStream} {cert : FarkasCert}
    (h : checkFarkasIneq (buildDairySlabLP lim ss).m (buildDairySlabLP lim ss).n
      (buildDairySlabLP lim ss).A (buildDairySlabLP lim ss).b cert = true) :
    ∀ x : Vec, ¬ DairySlabEndpoints lim (dairyBlendOf ss x) :=
  dairyLPWith_farkas_sound h

theorem dairyBoxLP_farkas_sound {lim : DairyLimits} {ss : List DairyStream} {cert : FarkasCert}
    (h : checkFarkasIneq (buildDairyBoxLP lim ss).m (buildDairyBoxLP lim ss).n
      (buildDairyBoxLP lim ss).A (buildDairyBoxLP lim ss).b cert = true) :
    ∀ x : Vec, ¬ DairyBoxEndpoints lim (dairyBlendOf ss x) :=
  dairyLPWith_farkas_sound h

theorem dairyPrimalObj_of_check {m n : Nat} {A : Mat} {b c : Vec} {cert : PrimalDualCert}
    (h : checkPrimalDual m n A b c cert = true) :
    cert.primalObj = dot n c (Vec.ofList cert.primal) := by
  simp only [checkPrimalDual, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

def checkDairyLPOptimalWith (lim : DairyLimits) (row : Nat → (DairyStream → Rat) × Rat)
    (ss : List DairyStream) (cert : PrimalDualCert) : Bool :=
  let lp := buildDairyLPWith row ss
  checkDairyBlendValid lim (dairyBlendOf ss (Vec.ofList cert.primal)) &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkDairyLPOptimalWith_sound {lim : DairyLimits} {row : Nat → (DairyStream → Rat) × Rat}
    {ss : List DairyStream} {cert : PrimalDualCert}
    (h : checkDairyLPOptimalWith lim row ss cert = true) :
    DairyEndpointsWith row (dairyBlendOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = dairyLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, DairyEndpointsWith row (dairyBlendOf ss x') →
      dairyLpCost ss (Vec.ofList cert.primal) ≤ dairyLpCost ss x' + cert.epsilon := by
  simp only [checkDairyLPOptimalWith, Bool.and_eq_true] at h
  have hs := checkPrimalDual_sound h.2
  refine ⟨dairyLPWith_feasible_endpoints hs.1 hs.2.1, dairyPrimalObj_of_check h.2, ?_⟩
  intro x' hE'
  have hf := dairyLPWith_of_endpoints hE'
  exact hs.2.2 x' hf.1 hf.2

def checkDairySlabOptimal (lim : DairyLimits) (ss : List DairyStream) (cert : PrimalDualCert) :
    Bool := checkDairyLPOptimalWith lim (dairyRow lim) ss cert

def checkDairyBoxOptimal (lim : DairyLimits) (ss : List DairyStream) (cert : PrimalDualCert) :
    Bool := checkDairyLPOptimalWith lim (dairyBoxRow lim) ss cert

theorem checkDairySlabOptimal_sound {lim : DairyLimits} {ss : List DairyStream}
    {cert : PrimalDualCert} (h : checkDairySlabOptimal lim ss cert = true) :
    DairySlabCompliant lim (dairyBlendOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = dairyLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, DairySlabEndpoints lim (dairyBlendOf ss x') →
      dairyLpCost ss (Vec.ofList cert.primal) ≤ dairyLpCost ss x' + cert.epsilon :=
  have hs := checkDairyLPOptimalWith_sound h
  ⟨dairySlabRobust hs.1, hs.2.1, hs.2.2⟩

theorem checkDairyBoxOptimal_sound {lim : DairyLimits} {ss : List DairyStream}
    {cert : PrimalDualCert} (h : checkDairyBoxOptimal lim ss cert = true) :
    DairyBoxCompliant lim (dairyBlendOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = dairyLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, DairyBoxEndpoints lim (dairyBlendOf ss x') →
      dairyLpCost ss (Vec.ofList cert.primal) ≤ dairyLpCost ss x' + cert.epsilon :=
  have hs := checkDairyLPOptimalWith_sound h
  ⟨dairyBoxRobust hs.1, hs.2.1, hs.2.2⟩

/-! ## Verdict with Farkas (length-guarded from day 1) -/

def evaluateDairyWithFarkas (lim : DairyLimits) (ss : List DairyStream) (xs : List Rat)
    (ray : FarkasCert) : Verdict :=
  if xs.length != ss.length then .invalid
  else
    match evaluateDairy lim (dairyBlendOf ss (Vec.ofList xs)) with
    | .indeterminate =>
        if checkFarkasIneq (buildDairySlabLP lim ss).m (buildDairySlabLP lim ss).n
            (buildDairySlabLP lim ss).A (buildDairySlabLP lim ss).b ray then .infeasible
        else .indeterminate
    | v => v

theorem evaluateDairyWithFarkas_length_mismatch (lim : DairyLimits) (ss : List DairyStream)
    (xs : List Rat) (ray : FarkasCert) (hlen : xs.length ≠ ss.length) :
    evaluateDairyWithFarkas lim ss xs ray = .invalid := by
  unfold evaluateDairyWithFarkas
  simp [hlen]

theorem evaluateDairyWithFarkas_length {lim : DairyLimits} {ss : List DairyStream}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateDairyWithFarkas lim ss xs ray ≠ .invalid) :
    xs.length = ss.length := by
  by_cases hl : xs.length = ss.length
  · exact hl
  · exact absurd (evaluateDairyWithFarkas_length_mismatch lim ss xs ray hl) h

theorem evaluateDairyWithFarkas_infeasible_sound {lim : DairyLimits} {ss : List DairyStream}
    {xs : List Rat} {ray : FarkasCert}
    (h : evaluateDairyWithFarkas lim ss xs ray = .infeasible) :
    (∀ x : Vec, ¬ DairySlabEndpoints lim (dairyBlendOf ss x)) ∧
    ∀ x : Vec, checkDairySlabRobust lim (dairyBlendOf ss x) = false := by
  have hF : checkFarkasIneq (buildDairySlabLP lim ss).m (buildDairySlabLP lim ss).n
      (buildDairySlabLP lim ss).A (buildDairySlabLP lim ss).b ray = true := by
    unfold evaluateDairyWithFarkas at h
    split at h
    · cases h
    · split at h
      · split at h
        · assumption
        · cases h
      · exact absurd h (evaluateDairy_ne_infeasible lim _)
  have hno := dairySlabLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkDairySlabRobust lim (dairyBlendOf ss x) with
  | false => rfl
  | true => exact absurd (checkDairySlabRobust_endpoints hc) (hno x)

theorem evaluateDairyWithFarkas_verified_sound {lim : DairyLimits} {ss : List DairyStream}
    {xs : List Rat} {ray : FarkasCert} (h : evaluateDairyWithFarkas lim ss xs ray = .verified) :
    DairySlabCompliant lim (dairyBlendOf ss (Vec.ofList xs)) := by
  apply evaluateDairy_verified_sound
  unfold evaluateDairyWithFarkas at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · assumption

/-! ## Dairy Price of Robustness -/

def nominalDairyStream (s : DairyStream) (c : DairyComp) : DairyStream :=
  { s with fat := ⟨c.fat, c.fat⟩, msnf := ⟨c.msnf, c.msnf⟩, water := ⟨c.water, c.water⟩ }

def nominalDairyStreams (ss : List DairyStream) (noms : List DairyComp) : List DairyStream :=
  List.zipWith nominalDairyStream ss noms

def checkInDairySlab (c : DairyComp) (s : DairyStream) : Bool :=
  decide (s.fat.lo ≤ c.fat) && decide (c.fat ≤ s.fat.hi) && decide (s.msnf.lo ≤ c.msnf) &&
  decide (c.msnf ≤ s.msnf.hi) && decide (s.water.lo ≤ c.water) && decide (c.water ≤ s.water.hi) &&
  decide (c.fat + c.msnf + c.water = 1)

theorem checkInDairySlab_sound {c : DairyComp} {s : DairyStream}
    (h : checkInDairySlab c s = true) : c.InDairySlab s := by
  simp only [checkInDairySlab, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨f1, f2⟩, m1⟩, m2⟩, w1⟩, w2⟩, hs⟩ := h
  exact ⟨⟨f1, f2⟩, ⟨m1, m2⟩, ⟨w1, w2⟩, hs⟩

/-- Every nominal composition is mass-closed inside its COA box. -/
def checkNominalDairyInSlab : List DairyStream → List DairyComp → Bool
  | [], [] => true
  | s :: ss, c :: cs => checkInDairySlab c s && checkNominalDairyInSlab ss cs
  | _, _ => false

theorem checkNominalDairyInSlab_realizes :
    ∀ {ss : List DairyStream} {noms : List DairyComp}, checkNominalDairyInSlab ss noms = true →
      ∀ x : Vec, RealizesDairy (dairyBlendOf ss x) noms
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by simp [checkNominalDairyInSlab] at h
  | _ :: _, [], h, _ => by simp [checkNominalDairyInSlab] at h
  | s :: ss, c :: cs, h, x => by
      simp only [checkNominalDairyInSlab, Bool.and_eq_true] at h
      exact ⟨checkInDairySlab_sound h.1, checkNominalDairyInSlab_realizes h.2 (fun j => x (j + 1))⟩

/-- Slab Price of Robustness: nominals realizable, `ε = 0` on both certificates, robust optimum
    over the slab LP and nominal optimum over point-box nominal streams. -/
def checkDairySlabPoR (lim : DairyLimits) (ss : List DairyStream) (noms : List DairyComp)
    (rob nom : PrimalDualCert) : Bool :=
  checkNominalDairyInSlab ss noms && decide (rob.epsilon = 0) && decide (nom.epsilon = 0) &&
  checkDairySlabOptimal lim ss rob && checkDairySlabOptimal lim (nominalDairyStreams ss noms) nom

theorem checkDairySlabPoR_sound {lim : DairyLimits} {ss : List DairyStream}
    {noms : List DairyComp} {rob nom : PrimalDualCert}
    (h : checkDairySlabPoR lim ss noms rob nom = true) :
    (∀ x : Vec, RealizesDairy (dairyBlendOf ss x) noms) ∧ rob.epsilon = 0 ∧ nom.epsilon = 0 ∧
    DairySlabCompliant lim (dairyBlendOf ss (Vec.ofList rob.primal)) ∧
    rob.primalObj = dairyLpCost ss (Vec.ofList rob.primal) ∧
    (∀ x' : Vec, DairySlabEndpoints lim (dairyBlendOf ss x') →
      dairyLpCost ss (Vec.ofList rob.primal) ≤ dairyLpCost ss x') ∧
    nom.primalObj = dairyLpCost (nominalDairyStreams ss noms) (Vec.ofList nom.primal) ∧
    (∀ x' : Vec, DairySlabEndpoints lim (dairyBlendOf (nominalDairyStreams ss noms) x') →
      dairyLpCost (nominalDairyStreams ss noms) (Vec.ofList nom.primal) ≤
        dairyLpCost (nominalDairyStreams ss noms) x') := by
  simp only [checkDairySlabPoR, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hbox, her⟩, hen⟩, hr⟩, hn⟩ := h
  have sr := checkDairySlabOptimal_sound hr
  have sn := checkDairySlabOptimal_sound hn
  refine ⟨checkNominalDairyInSlab_realizes hbox, her, hen, sr.1, sr.2.1, ?_, sn.2.1, ?_⟩
  · intro x' hx'; have := sr.2.2 x' hx'; rw [her] at this; grind
  · intro x' hx'; have := sn.2.2 x' hx'; rw [hen] at this; grind

/-! ## Coriolis silo metering -/

/-- Silo batch mass (kg) and per-stream fractional metering tolerances `τ j` (`± B τ j` kg). -/
structure DairyScaleSpec where
  batchMassKg : Rat
  taus : List Rat
  deriving Repr, DecidableEq

/-- 10,000 kg silo: ±10 kg raw milk and raw skim, ±2 kg cream and condensed skim, 0 kg on the
    closed, unused NFDM chute (order: raw milk, skim, cream, condensed skim, NFDM). -/
def defaultDairyScale : DairyScaleSpec := ⟨10000, [1/1000, 1/1000, 2/10000, 2/10000, 0]⟩

def checkDairyScaleValid (ss : List DairyStream) (scale : DairyScaleSpec) : Bool :=
  decide (0 < scale.batchMassKg) && scale.taus.length == ss.length &&
  scale.taus.all (fun t => decide (0 ≤ t)) &&
  decide (vsum ss.length (Vec.ofList scale.taus) < 1)

/-- Rows 0–1 (weights sum to 1) are unshifted; rows 2–9 are shifted. -/
def dairyIsShifted (i : Nat) : Bool := !(i == 0 || i == 1)

def dairyScaleShift (lim : DairyLimits) (ss : List DairyStream) (taus : List Rat) (i : Nat) : Rat :=
  vsum ss.length (fun j => qabs (dRowOf (dairyRow lim i).1 ss j - (dairyRow lim i).2) *
    Vec.ofList taus j)

/-- **Metered slab LP:** every row except 0–1 has `rhs + ∑ |a j - rhs| τ j`. Row 2
    (`addedWater = 0`) is shifted too: it is sound for any `τ`, and the shift is exactly zero
    when no added-water stream is present (the benchmark). -/
def buildDairyScaleLP (lim : DairyLimits) (ss : List DairyStream) (taus : List Rat) : DairyLP :=
  ⟨dairyM, ss.length, fun i j => dRowOf (dairyRow lim i).1 ss j,
   fun i => (dairyRow lim i).2 + if dairyIsShifted i then dairyScaleShift lim ss taus i else 0,
   dRowOf (fun s => s.costPerKg) ss⟩

theorem dRowOf_const (c : Rat) : ∀ (ss : List DairyStream) (j : Nat), j < ss.length →
    dRowOf (fun _ => c) ss j = c
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: ss, j + 1, h => dRowOf_const c ss j (by simp at h; omega)

theorem dairy_vsum_mul_div (n : Nat) (a μ : Nat → Rat) (S : Rat) :
    vsum n (fun j => a j * (μ j / S)) = vsum n (fun j => a j * μ j) / S := by
  rw [Rat.div_def, ← vsum_const_mul_left]
  exact vsum_congr (fun j _ => by rw [Rat.div_def]; grind)

theorem dLinSum_normalized (g : DairyStream → Rat) (ss : List DairyStream) (m : Vec) :
    dLinSum g (dairyBlendOf ss (fun j => m j / vsum ss.length m)) =
      vsum ss.length (fun j => dRowOf g ss j * m j) / vsum ss.length m := by
  rw [dLinSum_dairyBlendOf, dairyDot_eq_vsum, dairy_vsum_mul_div]

theorem dairy_sum_const (c : Rat) (ss : List DairyStream) (m : Vec) :
    vsum ss.length (fun j => dRowOf (fun _ => c) ss j * m j) = c * vsum ss.length m := by
  rw [← vsum_smul]; exact vsum_congr (fun j hj => by rw [dRowOf_const c ss j hj])

/-- Normalized weighings meet the endpoint conditions when every shifted row holds in ratio
    form. -/
theorem dairyEndpoints_of_ratios {lim : DairyLimits} {ss : List DairyStream} {m : Vec}
    (hS : 0 < vsum ss.length m) (hm : ∀ j < ss.length, 0 ≤ m j)
    (h : ∀ i < dairyM, dairyIsShifted i = true →
      (dairyRow lim i).2 ≤
        vsum ss.length (fun j => dRowOf (dairyRow lim i).1 ss j * m j) / vsum ss.length m) :
    DairySlabEndpoints lim (dairyBlendOf ss (fun j => m j / vsum ss.length m)) := by
  have hinv : 0 ≤ (vsum ss.length m)⁻¹ := by have := Rat.inv_pos.mpr hS; grind
  have hc : vsum ss.length m * (vsum ss.length m)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  refine ⟨dairyWeightsNonneg_blendOf ss _ (fun j hj => by
    rw [Rat.div_def]; exact Rat.mul_nonneg (hm j hj) hinv), fun i hi => ?_⟩
  rw [dLinSum_normalized]
  by_cases h0 : i = 0
  · subst h0; simp only [dairyRow, dairyRowWith]; rw [dairy_sum_const, Rat.div_def]; grind
  by_cases h1 : i = 1
  · subst h1; simp only [dairyRow, dairyRowWith]; rw [dairy_sum_const, Rat.div_def]; grind
  exact h i hi (by simp [dairyIsShifted, h0, h1])

/-- **Metering soundness.** A target `x` feasible for the metered LP stays compliant for every
    metered fraction vector `μ ≥ 0` with `|μ j - x j| ≤ τ j` (normalized by its total) and every
    mass-closed lot.

    Weighing domain (P5-03): `[x j - τ j, x j + τ j]` is exactly the physical metering set when
    `x j ≥ τ j` for all `j`; when `0 ≤ x j < τ j` it is conservatively sufficient. Set `τ j = 0`
    for an unused stream (the closed NFDM chute). LP optimality is over the shifted LP. -/
theorem dairyScaleLP_feasible_sound {lim : DairyLimits} {ss : List DairyStream}
    {taus : List Rat} {x : Vec}
    (hτ : vsum ss.length (Vec.ofList taus) < 1)
    (hAx : ∀ i < dairyM, (buildDairyScaleLP lim ss taus).b i ≤
      mulVec (buildDairyScaleLP lim ss taus).A ss.length x i) :
    ∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧ x j - Vec.ofList taus j ≤ μ j ∧
        μ j ≤ x j + Vec.ofList taus j) →
      DairySlabCompliant lim (dairyBlendOf ss (fun j => μ j / vsum ss.length μ)) := by
  intro μ hμ
  have hsum : vsum ss.length x = 1 := by
    have r0 := hAx 0 (by decide)
    have r1 := hAx 1 (by decide)
    simp only [buildDairyScaleLP, mulVec, dairyDot_eq_vsum, dairyRow, dairyRowWith,
      dairyIsShifted] at r0 r1
    simp at r0 r1
    rw [dairy_sum_const] at r0 r1
    grind
  have hS : 0 < vsum ss.length μ := symMassBox_sum_pos hsum hτ (fun j hj => (hμ j hj).2.1)
  apply dairySlabRobust
  apply dairyEndpoints_of_ratios hS (fun j hj => (hμ j hj).1)
  intro i hi hsh
  have r := hAx i hi
  simp only [buildDairyScaleLP, hsh, ↓reduceIte, mulVec, dairyDot_eq_vsum, dairyScaleShift] at r
  exact symMassBox_ratio_ge hsum hτ (fun j hj => (hμ j hj).2) r

/-- Metered optimum: valid blend, valid metering spec and an optimal certificate for the
    metered LP. Weighing domain as in `dairyScaleLP_feasible_sound`. -/
def checkDairyScaleOptimal (lim : DairyLimits) (ss : List DairyStream) (scale : DairyScaleSpec)
    (cert : PrimalDualCert) : Bool :=
  let lp := buildDairyScaleLP lim ss scale.taus
  checkDairyBlendValid lim (dairyBlendOf ss (Vec.ofList cert.primal)) &&
  checkDairyScaleValid ss scale && checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkDairyScaleOptimal_sound {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {cert : PrimalDualCert}
    (h : checkDairyScaleOptimal lim ss scale cert = true) :
    (∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧
        Vec.ofList cert.primal j - Vec.ofList scale.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList cert.primal j + Vec.ofList scale.taus j) →
      DairySlabCompliant lim (dairyBlendOf ss (fun j => μ j / vsum ss.length μ))) ∧
    cert.primalObj = dairyLpCost ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, (∀ j < ss.length, 0 ≤ x' j) →
      (∀ i < dairyM, (buildDairyScaleLP lim ss scale.taus).b i ≤
        mulVec (buildDairyScaleLP lim ss scale.taus).A ss.length x' i) →
      dairyLpCost ss (Vec.ofList cert.primal) ≤ dairyLpCost ss x' + cert.epsilon := by
  simp only [checkDairyScaleOptimal, checkDairyScaleValid, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨_, ⟨⟨_, _⟩, hτ⟩⟩, hpd⟩ := h
  have hs := checkPrimalDual_sound hpd
  exact ⟨dairyScaleLP_feasible_sound hτ hs.2.1, dairyPrimalObj_of_check hpd, hs.2.2⟩

/-! ## Silo batch sheets (kg) -/

/-- Normalized batch fractions `M j / ∑ M`. -/
def dairyBatchBlend (ss : List DairyStream) (masses : List Rat) : DairyBlend :=
  dairyBlendOf ss (fun j => Vec.ofList masses j / vsum ss.length (Vec.ofList masses))

/-- Every shifted row holds at the worst metering in `[M j - B τ j, M j + B τ j]` kg. -/
def checkDairyBatchRows (lim : DairyLimits) (ss : List DairyStream) (scale : DairyScaleSpec)
    (masses : List Rat) : Bool :=
  allLt dairyM (fun i => !dairyIsShifted i ||
    decide (0 ≤ vsum ss.length (fun j =>
      lowerTerm (dRowOf (dairyRow lim i).1 ss j - (dairyRow lim i).2)
        (Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j)
        (Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j))))

/-- One non-negative mass per stream summing to the declared batch mass, a valid metering spec
    and a valid normalized blend. -/
def checkDairyBatchInputsValid (lim : DairyLimits) (ss : List DairyStream)
    (scale : DairyScaleSpec) (masses : List Rat) : Bool :=
  masses.length == ss.length && checkDairyScaleValid ss scale &&
  masses.all (fun m => decide (0 ≤ m)) &&
  decide (vsum ss.length (Vec.ofList masses) = scale.batchMassKg) &&
  checkDairyBlendValid lim (dairyBatchBlend ss masses)

/-- Silo batch check: valid inputs, positive minimum batch mass, every shifted row at the
    worst metering. Exact when `M j ≥ B τ j` for every `j`, conservatively sufficient
    otherwise (P5-03). Fractional semantics only; see `checkDesignatedDairyBatch`. -/
def checkDairyBatch (lim : DairyLimits) (ss : List DairyStream) (scale : DairyScaleSpec)
    (masses : List Rat) : Bool :=
  checkDairyBatchInputsValid lim ss scale masses &&
  decide (0 < vsum ss.length (fun j =>
    Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j)) &&
  checkDairyBatchRows lim ss scale masses

def evaluateDairyBatch (lim : DairyLimits) (ss : List DairyStream) (scale : DairyScaleSpec)
    (masses : List Rat) : Verdict :=
  if checkDairyBatchInputsValid lim ss scale masses = false then .invalid
  else if checkDairyBatch lim ss scale masses then .verified
  else .indeterminate

theorem evaluateDairyBatch_length_mismatch (lim : DairyLimits) (ss : List DairyStream)
    (scale : DairyScaleSpec) (masses : List Rat) (hlen : masses.length ≠ ss.length) :
    evaluateDairyBatch lim ss scale masses = .invalid := by
  unfold evaluateDairyBatch; simp [checkDairyBatchInputsValid, hlen]

/-- **Silo batch soundness.** A passing sheet stays compliant for every actual metering within
    `± B τ j` kg of each sheet mass and every mass-closed lot in its COA box. -/
theorem checkDairyBatch_sound {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat} (h : checkDairyBatch lim ss scale masses = true) :
    ∀ m : Vec, (∀ j < ss.length, 0 ≤ m j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      DairySlabCompliant lim (dairyBlendOf ss (fun j => m j / vsum ss.length m)) := by
  intro m hm
  simp only [checkDairyBatch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hpos⟩, hrows⟩ := h
  have hS : 0 < vsum ss.length m := by
    have := vsum_le (fun j hj => (hm j hj).2.1); grind
  apply dairySlabRobust
  apply dairyEndpoints_of_ratios hS (fun j hj => (hm j hj).1)
  intro i hi hsh
  have r := allLt_sound hrows i hi
  simp only [hsh, Bool.not_true, Bool.false_or, decide_eq_true_eq] at r
  exact massBox_ratio_ge ⟨fun j hj => (hm j hj).2, hS⟩ r

theorem evaluateDairyBatch_verified_sound {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat}
    (h : evaluateDairyBatch lim ss scale masses = .verified) :
    checkDairyBatch lim ss scale masses = true := by
  unfold evaluateDairyBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem dairyOfList_nonneg {l : List Rat} (h : l.all (fun t => decide (0 ≤ t)) = true)
    (j : Nat) : 0 ≤ Vec.ofList l j := by
  simp only [Vec.ofList, List.all_eq_true, decide_eq_true_eq] at h ⊢
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact Rat.le_refl
  | some v => exact h v (List.mem_of_getElem? hj)

/-- **Non-vacuity.** A passing sheet lies in its own metering box. -/
theorem checkDairyBatch_nonempty {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat} (h : checkDairyBatch lim ss scale masses = true) :
    let m := Vec.ofList masses
    ∀ j < ss.length, 0 ≤ m j ∧ m j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
      m j ≤ m j + scale.batchMassKg * Vec.ofList scale.taus j := by
  intro m j _
  simp only [checkDairyBatch, checkDairyBatchInputsValid, checkDairyScaleValid, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, ⟨⟨⟨hB, _⟩, hτ⟩, _⟩⟩, hm⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h0 : 0 ≤ scale.batchMassKg * Vec.ofList scale.taus j :=
    Rat.mul_nonneg (Rat.le_of_lt hB) (dairyOfList_nonneg hτ j)
  exact ⟨dairyOfList_nonneg hm j, by grind, by grind⟩

/-! ## Designated 10,000 kg silo sheet on a 1 kg grid -/

/-- Every mass is a multiple of `1 / gridDen` kg. -/
def checkDairyOnGrid (gridDen : Nat) (masses : List Rat) : Bool :=
  masses.all (fun m => decide ((m * gridDen).den = 1))

def isDesignatedDairyScale (scale : DairyScaleSpec) : Bool :=
  decide (scale.batchMassKg = 10000) && decide (scale.taus = defaultDairyScale.taus)

/-- The caller's limits are exactly the modeled baseline (P6-01). -/
def isDesignatedDairyLimits (lim : DairyLimits) : Bool := decide (lim = defaultDairyLimits)

/-- The canonical meter assignment: raw milk, skim, cream, condensed skim, NFDM. -/
def canonicalDairyRoles : List DairyRole := [.rawMilk, .skimMilk, .cream, .condensedSkim, .nfdm]

def isCanonicalDairyRoles (ss : List DairyStream) : Bool :=
  decide (ss.map (·.role) = canonicalDairyRoles)

def dairyNodup : List (List Char) → Bool
  | [] => true
  | x :: xs => !xs.contains x && dairyNodup xs

/-- Every trimmed name is non-blank and no two positions share a trimmed name. -/
def checkDairyNamesTrimmedDistinct (ss : List DairyStream) : Bool :=
  let ns := ss.map (fun s => dairyTrimName s.name)
  ns.all (· != []) && dairyNodup ns

theorem isDesignatedDairyLimits_sound {lim : DairyLimits} (h : isDesignatedDairyLimits lim = true) :
    lim = defaultDairyLimits := of_decide_eq_true h

theorem isCanonicalDairyRoles_length {ss : List DairyStream}
    (h : isCanonicalDairyRoles ss = true) : ss.length = 5 := by
  have h' := congrArg List.length (of_decide_eq_true h)
  simpa [canonicalDairyRoles] using h'

/-- The NFDM chute of the designated scale has zero metering tolerance. -/
theorem defaultDairyScale_nfdm_zero : Vec.ofList defaultDairyScale.taus 4 = 0 := by decide +kernel

theorem defaultDairyScale_values :
    defaultDairyScale.batchMassKg = 10000 ∧
    defaultDairyScale.taus = [1/1000, 1/1000, 2/10000, 2/10000, 0] := ⟨rfl, rfl⟩

/-- Designated silo sheet (P6-01, P6-05a): `defaultDairyLimits`, `defaultDairyScale`, the
    canonical role order, distinct non-blank trimmed names, whole-kg masses, the closed NFDM
    chute (`masses[4] = 0`, matching its zero tolerance), and `checkDairyBatch`. Positive NFDM
    dosing must use the generic `evaluateDairyBatch` with a positive `τ 4`. -/
def checkDesignatedDairyBatch (lim : DairyLimits) (ss : List DairyStream)
    (scale : DairyScaleSpec) (masses : List Rat) : Bool :=
  isDesignatedDairyLimits lim && isDesignatedDairyScale scale && isCanonicalDairyRoles ss &&
  checkDairyNamesTrimmedDistinct ss && checkDairyOnGrid 1 masses &&
  decide (Vec.ofList masses 4 = 0) && checkDairyBatch lim ss scale masses

/-- `.invalid` whenever an input or any designation precondition fails. -/
def evaluateDesignatedDairyBatch (lim : DairyLimits) (ss : List DairyStream)
    (scale : DairyScaleSpec) (masses : List Rat) : Verdict :=
  if !checkDairyBatchInputsValid lim ss scale masses || !isDesignatedDairyLimits lim ||
      !isDesignatedDairyScale scale || !isCanonicalDairyRoles ss ||
      !checkDairyNamesTrimmedDistinct ss || !checkDairyOnGrid 1 masses ||
      Vec.ofList masses 4 != 0 then .invalid
  else if checkDesignatedDairyBatch lim ss scale masses then .verified
  else .indeterminate

theorem checkDesignatedDairyBatch_sound {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat}
    (h : checkDesignatedDairyBatch lim ss scale masses = true) :
    lim = defaultDairyLimits ∧ scale.batchMassKg = 10000 ∧ scale.taus = defaultDairyScale.taus ∧
    isCanonicalDairyRoles ss = true ∧ ss.length = 5 ∧ checkDairyNamesTrimmedDistinct ss = true ∧
    checkDairyOnGrid 1 masses = true ∧ Vec.ofList masses 4 = 0 ∧
    ∀ m : Vec, (∀ j < ss.length, 0 ≤ m j ∧
        Vec.ofList masses j - scale.batchMassKg * Vec.ofList scale.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + scale.batchMassKg * Vec.ofList scale.taus j) →
      DairySlabCompliant lim (dairyBlendOf ss (fun j => m j / vsum ss.length m)) := by
  simp only [checkDesignatedDairyBatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hL, hS⟩, hR⟩, hN⟩, hgrid⟩, h4⟩, hb⟩ := h
  simp only [isDesignatedDairyScale, Bool.and_eq_true, decide_eq_true_eq] at hS
  exact ⟨isDesignatedDairyLimits_sound hL, hS.1, hS.2, hR, isCanonicalDairyRoles_length hR, hN,
    hgrid, of_decide_eq_true h4, checkDairyBatch_sound hb⟩

theorem checkDairyBatch_length {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat} (h : checkDairyBatch lim ss scale masses = true) :
    masses.length = ss.length := by
  simp only [checkDairyBatch, checkDairyBatchInputsValid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

theorem checkDesignatedDairyBatch_length {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat}
    (h : checkDesignatedDairyBatch lim ss scale masses = true) : masses.length = 5 := by
  have hs := checkDesignatedDairyBatch_sound h
  simp only [checkDesignatedDairyBatch, Bool.and_eq_true] at h
  rw [checkDairyBatch_length h.2, hs.2.2.2.2.1]

theorem evaluateDesignatedDairyBatch_verified_sound {lim : DairyLimits} {ss : List DairyStream}
    {scale : DairyScaleSpec} {masses : List Rat}
    (h : evaluateDesignatedDairyBatch lim ss scale masses = .verified) :
    checkDesignatedDairyBatch lim ss scale masses = true := by
  unfold evaluateDesignatedDairyBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

end RobustFormulation
