import RobustFormulation.SlabCore
import RobustFormulation.Checker
import RobustFormulation.BiosecurityRation

/-!
# Phase 8.1: operational guardbands, universal fiber energy and portion heterogeneity

Track E (SPEC.md §12; `audits/phase-8-1/Phase8_1-Spec-and-Handoff.md`), closing Gate 3 `P8-02b`
and the batch-mean caveat of `P8-09`. A strictly additive layer: this module imports only
`SlabCore`, `Checker` and `BiosecurityRation`, never names a meat, dairy or CPG type, and leaves
every Phase 1–8 definition and benchmark untouched.

Three simultaneous operational extensions, each reduced to a linear row (no bilinearity):

* **Universal fiber energy** `e_fib ∈ [0, fibMax]` kcal per kg of fiber (default `2000`, FAO
  Food and Nutrition Paper 77 Ch. 3's general 2.0 kcal/g (8 kJ/g) factor, derived from an
  assumed 70% fermentability; a modeling band, not an empirical ceiling for every fiber). The
  carbohydrate coordinate is available carbohydrate as separated in FNP 77 Ch. 2, not total
  carbohydrate by difference. Because every admissible lot has `0 ≤ fiber`,
  energy is smallest at `e_fib = 0` (row 2) and the protein and fat energy-share margins are
  smallest at `e_fib = fibMax` (rows 3–4): `bioOp_fiber_kcal_mono`, `bioOp_fiber_prot_mono`,
  `bioOp_fiber_fat_mono`.
* **Individual portion heterogeneity** `α ∈ [1 - δ_p, 1 + δ_p]`, `0 ≤ δ_p < 1` (default
  `±5%`): a recipient gets `α / P` of a homogeneously mixed `P`-person-day batch. Absolute daily
  floors tighten to `(L + margin) / (1 - δ_p)`, absolute ceilings to `(U - margin) / (1 + δ_p)`
  (`bioOp_portion_floor_div`, `bioOp_portion_ceil_div`); the protein and fat energy shares,
  average moisture and average aflatoxin are ratios and do not depend on `α > 0`. Stock caps and
  the airlift mass band stay batch-level constraints.
* **Explicit guardbands** `BioMargins` on energy, the two shares, lysine, vitamin A, DON and the
  stock caps (`tightenBioCaps` subtracts the cap buffer from every positive cap and never clamps:
  a cap in `(0, marginCapKg)` becomes negative and is rejected as `.invalid`).

`bioOpRow` is the canonical `11 + n`-row LP of `BiosecurityRation` on the tightened limits and
caps, with rows 3–4 at `fibMax`. `bioOpSlabRobust` proves that its endpoint conditions imply
`BioOpSlabCompliant`: compliance for **every** residual-closed COA lot, every admissible trace
concentration, every fiber energy factor in `[0, fibMax]` and every portion `α` in
`[1 - δ_p, 1 + δ_p]` at once. The scale LP, depot batch and deployability bridge follow the
Phase 8 three-tier pattern (generic / designated / frozen in the generated witness module).

**Trusted computing base (outside what is proved).** Portion scaling assumes **homogeneous
batch mixing**: every portion is `α / P` of the same blend, so single-scoop segregation or
demixing of dense premix and light flour is not modeled; premix and portion uniformity must be
verified physically before field use (the guarded sheet's headroom is documented in the
generated Phase 8.1 witness module). The limit profiles (e.g. Sphere Handbook 2018) are humanitarian
planning targets, not statutes or individual clinical standards. All Phase 8 exclusions are
retained:
supplier COA honesty and bulk mycotoxin sampling variance (FAO sampling review, ch. 5),
acetylated / modified DON, DIAAS / PDCAAS, cooking losses and water safety, water activity and
shelf life, micronutrients beyond vitamin A, non-`60 kg` sub-populations, and depot scoop errors
outside `± P τ j`.

Names carry a `bioOp` / `BioOp` / `Op` prefix.
-/

namespace RobustFormulation

/-! ## Guardbands and the operational spec -/

/-- Explicit operational guardbands (per person-day): energy (kcal), protein and fat energy
    shares (fractions), lysine (g), vitamin A (µg RAE), DON (µg) and a stock-cap buffer (kg). -/
structure BioMargins where
  marginKcal : Rat
  marginProtShare : Rat
  marginFatShare : Rat
  marginLysineG : Rat
  marginVitAUg : Rat
  marginDonUg : Rat
  marginCapKg : Rat
  deriving Repr, DecidableEq

def zeroBioMargins : BioMargins := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Default guardbands: `+25 kcal`, `+0.5%` protein and fat energy share, `0 g` lysine,
    `+20 µg RAE` vitamin A, `-3 µg` DON and a `5 kg / 1,000 person-day` stock buffer. -/
def defaultBioMargins : BioMargins := ⟨25, 1/200, 1/200, 0, 20, 3, 1/200⟩

def BioMargins.Nonneg (m : BioMargins) : Prop :=
  0 ≤ m.marginKcal ∧ 0 ≤ m.marginProtShare ∧ 0 ≤ m.marginFatShare ∧ 0 ≤ m.marginLysineG ∧
    0 ≤ m.marginVitAUg ∧ 0 ≤ m.marginDonUg ∧ 0 ≤ m.marginCapKg

def checkBioMarginsValid (m : BioMargins) : Bool :=
  decide (0 ≤ m.marginKcal) && decide (0 ≤ m.marginProtShare) && decide (0 ≤ m.marginFatShare) &&
    decide (0 ≤ m.marginLysineG) && decide (0 ≤ m.marginVitAUg) && decide (0 ≤ m.marginDonUg) &&
    decide (0 ≤ m.marginCapKg)

theorem checkBioMarginsValid_sound {m : BioMargins} (h : checkBioMarginsValid m = true) :
    m.Nonneg := by
  simp only [checkBioMarginsValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Componentwise order on guardbands: `m2.Le m` when every margin of `m2` is at most `m`'s. -/
def BioMargins.Le (m2 m : BioMargins) : Prop :=
  m2.marginKcal ≤ m.marginKcal ∧ m2.marginProtShare ≤ m.marginProtShare ∧
    m2.marginFatShare ≤ m.marginFatShare ∧ m2.marginLysineG ≤ m.marginLysineG ∧
    m2.marginVitAUg ≤ m.marginVitAUg ∧ m2.marginDonUg ≤ m.marginDonUg ∧
    m2.marginCapKg ≤ m.marginCapKg

/-- Operational uncertainty: fiber energy factor range `[0, fibMax]` (kcal/kg of fiber), portion
    heterogeneity `±deltaP` and the guardbands. -/
structure BioOpSpec where
  fibMax : Rat
  deltaP : Rat
  margins : BioMargins
  deriving Repr, DecidableEq

/-- Default: fiber at `0–2 kcal/g`, portions `±5%`, `defaultBioMargins`. -/
def defaultBioOpSpec : BioOpSpec := ⟨2000, 1/20, defaultBioMargins⟩

/-- The unbuffered project profile at a given fiber range and portion band (no guardbands). -/
def unbufferedOpSpec (fibMax deltaP : Rat) : BioOpSpec := ⟨fibMax, deltaP, zeroBioMargins⟩

def checkBioOpSpecValid (op : BioOpSpec) : Bool :=
  decide (0 ≤ op.fibMax) && decide (0 ≤ op.deltaP) && decide (op.deltaP < 1) &&
    checkBioMarginsValid op.margins

theorem checkBioOpSpecValid_sound {op : BioOpSpec} (h : checkBioOpSpecValid op = true) :
    0 ≤ op.fibMax ∧ 0 ≤ op.deltaP ∧ op.deltaP < 1 ∧ op.margins.Nonneg := by
  simp only [checkBioOpSpecValid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, checkBioMarginsValid_sound h.2⟩

/-- `op2.Le op`: a narrower fiber range, a narrower portion band and smaller guardbands. -/
def BioOpSpec.Le (op2 op : BioOpSpec) : Prop :=
  op2.fibMax ≤ op.fibMax ∧ op2.deltaP ≤ op.deltaP ∧ op2.margins.Le op.margins

/-- Resilient reserve: peacetime stocks plus `0.06 kg/person-day` zero-DON microbial protein. -/
def resilientCaps : List Rat := [7/20, 7/20, 3/20, 2/25, 1/20, 1/100, 3/50]

/-- 1,000-person-day resilient depot: `± 1 kg` sacks (cereals, pulse), `± 0.2 kg` oil jerrycan,
    closed sugar chute, `± 0.02 kg` premix scoop and a `± 0.2 kg` microbial-protein bin. -/
def resilientDepot : BioDepotSpec :=
  ⟨1000, [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 1/5000]⟩

/-! ## Tightened limits and caps -/

/-- Subtract the buffer from every positive cap; a zero cap stays zero. A cap in `(0, buf)`
    becomes negative and `checkBioCapsValid` rejects it (never a silent clamp to `0`). -/
def tightenBioCaps (caps : List Rat) (buf : Rat) : List Rat :=
  caps.map (fun c => if c = 0 then 0 else c - buf)

theorem tightenBioCaps_length (caps : List Rat) (buf : Rat) :
    (tightenBioCaps caps buf).length = caps.length := by
  simp [tightenBioCaps]

theorem tightenBioCaps_getD (caps : List Rat) (buf : Rat) (j : Nat) :
    (tightenBioCaps caps buf).getD j 0 =
      if caps.getD j 0 = 0 then 0 else caps.getD j 0 - buf := by
  induction caps generalizing j with
  | nil => simp [tightenBioCaps]
  | cons c cs ih =>
      cases j with
      | zero => simp [tightenBioCaps]
      | succ j =>
          have := ih j
          simp only [tightenBioCaps, List.map_cons, List.getD_cons_succ] at this ⊢
          exact this

/-- Limits for the worst portion: floors `(L + margin) / (1 - δ_p)`, ceilings
    `(U - margin) / (1 + δ_p)`, shares raised by their margins; mass band, moisture and per-lot
    quarantine limits unchanged. -/
def tightenBioOpLimits (lim : BioLimits) (op : BioOpSpec) : BioLimits :=
  { lim with
    minKcal := (lim.minKcal + op.margins.marginKcal) / (1 - op.deltaP)
    minProtShare := lim.minProtShare + op.margins.marginProtShare
    minFatShare := lim.minFatShare + op.margins.marginFatShare
    minLysineG := (lim.minLysineG + op.margins.marginLysineG) / (1 - op.deltaP)
    minVitAUg := (lim.minVitAUg + op.margins.marginVitAUg) / (1 - op.deltaP)
    maxVitAUg := lim.maxVitAUg / (1 + op.deltaP)
    maxDonUg := (lim.maxDonUg - op.margins.marginDonUg) / (1 + op.deltaP)
    maxSugarKg := lim.maxSugarKg / (1 + op.deltaP) }

/-- Valid base limits and caps, a valid spec, and valid tightened limits and caps. -/
def checkBioOpValid (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) : Bool :=
  checkBioLimitsValid lim && checkBioCapsValid caps && checkBioOpSpecValid op &&
    checkBioLimitsValid (tightenBioOpLimits lim op) &&
    checkBioCapsValid (tightenBioCaps caps op.margins.marginCapKg)

theorem checkBioOpValid_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    (h : checkBioOpValid lim caps op = true) :
    checkBioLimitsValid lim = true ∧ checkBioCapsValid caps = true ∧
      checkBioOpSpecValid op = true ∧ checkBioLimitsValid (tightenBioOpLimits lim op) = true ∧
      checkBioCapsValid (tightenBioCaps caps op.margins.marginCapKg) = true := by
  simp only [checkBioOpValid, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- A valid operational configuration has valid tightened limits and caps. -/
theorem tightenBioOpLimits_valid {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    (h : checkBioOpValid lim caps op = true) :
    checkBioLimitsValid (tightenBioOpLimits lim op) = true ∧
      checkBioCapsValid (tightenBioCaps caps op.margins.marginCapKg) = true :=
  ⟨(checkBioOpValid_sound h).2.2.2.1, (checkBioOpValid_sound h).2.2.2.2⟩

/-! ## Universal compliance -/

/-- Compliance of one recipient's portion `α / P` of a homogeneously mixed batch whose per
    person-day mean is `b`, realized by proximate lots `r` and traces `lys vitA afl don`, with
    fiber counted at `eFib` kcal/kg. Absolute daily amounts scale by `α`; the two energy shares,
    moisture and the stock caps (batch level, buffered) do not.

    Raw predicate: the realization premises are part of `BioOpSlabCompliant`, not of this
    proposition. A standalone caller must supply `RealizesBio b r` (and the `RealizesTr` facts it
    lists) and `checkBioOpValid`; every end-to-end soundness theorem already discharges them. -/
def BioPortionCompliant (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation)
    (r : List BioComp) (lys vitA afl don : List Rat) (eFib α : Rat) : Prop :=
  BioWeightsNonneg b ∧ (∀ l ∈ b, checkBioCommodityValid lim l.1 = true) ∧
  b.length = caps.length ∧
  (∀ j < caps.length, bWeightAt b j ≤ (tightenBioCaps caps op.margins.marginCapKg).getD j 0) ∧
  RealizesTr (·.lysine) b lys ∧ RealizesTr (·.vitA) b vitA ∧
  RealizesTr (·.aflatoxin) b afl ∧ RealizesTr (·.don) b don ∧
  0 ≤ eFib ∧ eFib ≤ op.fibMax ∧ 1 - op.deltaP ≤ α ∧ α ≤ 1 + op.deltaP ∧
  lim.minRationKg ≤ bWeightSum b ∧ bWeightSum b ≤ lim.maxRationKg ∧
  lim.minKcal + op.margins.marginKcal ≤ α * bRealSum (bKcalKWith eFib) b r ∧
  (lim.minProtShare + op.margins.marginProtShare) * bRealSum (bKcalKWith eFib) b r ≤
    4000 * bRealSum bProteinK b r ∧
  (lim.minFatShare + op.margins.marginFatShare) * bRealSum (bKcalKWith eFib) b r ≤
    9000 * bRealSum bFatK b r ∧
  lim.minLysineG + op.margins.marginLysineG ≤ α * bTrSum b lys ∧
  lim.minVitAUg + op.margins.marginVitAUg ≤ α * bTrSum b vitA ∧
  α * bTrSum b vitA ≤ lim.maxVitAUg ∧
  α * bTrSum b don ≤ lim.maxDonUg - op.margins.marginDonUg ∧
  bRealSum bMoistureK b r ≤ lim.maxMoisture * bWeightSum b ∧
  α * bRoleSum .sugarStaple b ≤ lim.maxSugarKg

/-- **Universal operational compliance:** every residual-closed lot, every admissible trace
    concentration, every fiber energy factor `eFib ∈ [0, fibMax]` and every portion
    `α ∈ [1 - δ_p, 1 + δ_p]`.

    Raw predicate: it is vacuous for an invalid spec (e.g. `fibMax < 0`, where no `eFib` exists),
    so a standalone caller must also establish `checkBioOpValid lim caps op = true`, as every
    end-to-end soundness theorem (`evaluateBioOp_verified_sound`, `checkBioOpSlabOptimal_sound`,
    `checkBioOpDepotBatch_sound`) does. -/
def BioOpSlabCompliant (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) :
    Prop :=
  ∀ r lys vitA afl don eFib α, RealizesBio b r → RealizesTr (·.lysine) b lys →
    RealizesTr (·.vitA) b vitA → RealizesTr (·.aflatoxin) b afl → RealizesTr (·.don) b don →
    0 ≤ eFib → eFib ≤ op.fibMax → 1 - op.deltaP ≤ α → α ≤ 1 + op.deltaP →
    BioPortionCompliant lim caps op b r lys vitA afl don eFib α

/-! ## Reductions: portion scaling -/

/-- **Portion floor.** `T / (1 - δ) ≤ V` and `1 - δ ≤ α` give `T ≤ α · V` (`0 ≤ T`, `δ < 1`). -/
theorem bioOp_portion_floor_div {T δ α V : Rat} (hT : 0 ≤ T) (hδ1 : δ < 1)
    (h : T / (1 - δ) ≤ V) (hα : 1 - δ ≤ α) : T ≤ α * V := by
  have hd : 0 < 1 - δ := by grind
  have hc : (1 - δ) * (1 - δ)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hq : 0 ≤ T / (1 - δ) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hT (Rat.le_of_lt (Rat.inv_pos.mpr hd))
  have hV : 0 ≤ V := Rat.le_trans hq h
  have e : (1 - δ) * (T / (1 - δ)) = T := by rw [Rat.div_def]; grind
  have a1 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hd)
  have a2 := Rat.mul_le_mul_of_nonneg_right hα hV
  grind

/-- **Portion ceiling.** `V ≤ U / (1 + δ)` and `α ≤ 1 + δ` give `α · V ≤ U` (`0 ≤ V`, `0 ≤ δ`). -/
theorem bioOp_portion_ceil_div {U δ α V : Rat} (hV : 0 ≤ V) (hδ : 0 ≤ δ)
    (h : V ≤ U / (1 + δ)) (hα : α ≤ 1 + δ) : α * V ≤ U := by
  have hd : 0 < 1 + δ := by grind
  have hc : (1 + δ) * (1 + δ)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have e : (1 + δ) * (U / (1 + δ)) = U := by rw [Rat.div_def]; grind
  have a1 := Rat.mul_le_mul_of_nonneg_right hα hV
  have a2 := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hd)
  grind

theorem bioOp_le_of_neg_le {a b : Rat} (h : -a ≤ -b) : b ≤ a := by grind

theorem bioOp_nonneg_of_mul {α V : Rat} (hα : 0 < α) (h : 0 ≤ α * V) : 0 ≤ V := by
  have hc : α * α⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hα)) h
  grind

/-! ## Reductions: fiber energy -/

theorem bioOp_fiber_nonneg {lim : BioLimits} {s : BioCommodity} {c : BioComp}
    (hv : checkBioCommodityValid lim s = true) (hc : c.InBioSlab s) : 0 ≤ c.fiber := by
  have h1 : s.fiber.lo ≤ c.fiber := hc.1.2.2.2.1.1
  have h2 : 0 ≤ s.fiber.lo := by
    simp only [checkBioCommodityValid, checkUnitInterval, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    grind
  exact Rat.le_trans h2 h1

theorem bioOp_trace_lo_nonneg {lim : BioLimits} {s : BioCommodity}
    (hv : checkBioCommodityValid lim s = true) :
    0 ≤ s.lysine.lo ∧ 0 ≤ s.vitA.lo ∧ 0 ≤ s.don.lo := by
  simp only [checkBioCommodityValid, bioNonnegIv, Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- `bRealSum` is monotone in the functional over the realized lots. -/
theorem bioOp_bRealSum_mono {P : BioComp → BioCommodity → Prop} {k1 k2 : BioLinCoeff} :
    ∀ (b : BioRation) (r : List BioComp), BioWeightsNonneg b → BioRealizesWith P b r →
      (∀ l ∈ b, ∀ c, P c l.1 → k1.eval c ≤ k2.eval c) → bRealSum k1 b r ≤ bRealSum k2 b r
  | [], [], _, _, _ => by simp only [bRealSum]; grind
  | [], _ :: _, _, hr, _ => by simp [BioRealizesWith] at hr
  | _ :: _, [], _, hr, _ => by simp [BioRealizesWith] at hr
  | (s, x) :: ls, c :: cs, hw, hr, hk => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bioOp_bRealSum_mono ls cs hls hr.2 (fun l hl => hk l (by simp [hl]))
      have h1 := Rat.mul_le_mul_of_nonneg_left (hk (s, x) (by simp) c hr.1) hx
      simp only [bRealSum]; grind

theorem bioOp_bLinSum_nonneg {g : BioCommodity → Rat} :
    ∀ (b : BioRation), BioWeightsNonneg b → (∀ l ∈ b, 0 ≤ g l.1) → 0 ≤ bLinSum g b
  | [], _, _ => by simp only [bLinSum]; grind
  | (s, x) :: ls, hw, hg => by
      obtain ⟨hx, hls⟩ := bioWeights_cons hw
      have ih := bioOp_bLinSum_nonneg ls hls (fun l hl => hg l (by simp [hl]))
      have h1 := Rat.mul_nonneg hx (hg (s, x) (by simp))
      simp only [bLinSum]; grind

/-- **Energy is smallest at the lowest fiber factor.** -/
theorem bioOp_fiber_kcal_mono {lim : BioLimits} {b : BioRation} {r : List BioComp} {e1 e2 : Rat}
    (hw : BioWeightsNonneg b) (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true)
    (hr : RealizesBio b r) (he : e1 ≤ e2) :
    bRealSum (bKcalKWith e1) b r ≤ bRealSum (bKcalKWith e2) b r :=
  bioOp_bRealSum_mono b r hw hr (fun l hl c hc => by
    have hf := bioOp_fiber_nonneg (hv l hl) hc
    have m := Rat.mul_le_mul_of_nonneg_right he hf
    rw [bKcalKWith_eval, bKcalKWith_eval]; grind)

/-- **The protein energy-share margin is smallest at the highest fiber factor.** -/
theorem bioOp_fiber_prot_mono {lim : BioLimits} {b : BioRation} {r : List BioComp}
    {p e1 e2 : Rat} (hw : BioWeightsNonneg b)
    (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true) (hr : RealizesBio b r)
    (hp : 0 ≤ p) (he : e1 ≤ e2) :
    bRealSum (bProtShareKWith p e2) b r ≤ bRealSum (bProtShareKWith p e1) b r :=
  bioOp_bRealSum_mono b r hw hr (fun l hl c hc => by
    have hf := bioOp_fiber_nonneg (hv l hl) hc
    have m := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right he hf) hp
    rw [bProtShareKWith_eval, bProtShareKWith_eval, bKcalKWith_eval, bKcalKWith_eval]; grind)

/-- **The fat energy-share margin is smallest at the highest fiber factor.** -/
theorem bioOp_fiber_fat_mono {lim : BioLimits} {b : BioRation} {r : List BioComp}
    {f e1 e2 : Rat} (hw : BioWeightsNonneg b)
    (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true) (hr : RealizesBio b r)
    (hf0 : 0 ≤ f) (he : e1 ≤ e2) :
    bRealSum (bFatShareKWith f e2) b r ≤ bRealSum (bFatShareKWith f e1) b r :=
  bioOp_bRealSum_mono b r hw hr (fun l hl c hc => by
    have hf := bioOp_fiber_nonneg (hv l hl) hc
    have m := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right he hf) hf0
    rw [bFatShareKWith_eval, bFatShareKWith_eval, bKcalKWith_eval, bKcalKWith_eval]; grind)

/-! ## The operational rows (`11 + n`) -/

/-- Rows of `bioRowWith` with rows 3–4 (protein and fat energy shares) taken at fiber factor
    `fibMax`; every other row is the Phase 8 row. -/
def bioOpRowWith (U L : BioLinCoeff → BioCommodity → Rat) (lim : BioLimits) (caps : List Rat)
    (fibMax : Rat) : Nat → (Nat → BioCommodity → Rat) × Rat
  | 3 => (fun _ s => L (bProtShareKWith lim.minProtShare fibMax) s, 0)
  | 4 => (fun _ s => L (bFatShareKWith lim.minFatShare fibMax) s, 0)
  | i => bioRowWith U L lim caps i

theorem bioOpRowWith_of_ne {U L : BioLinCoeff → BioCommodity → Rat} {lim : BioLimits}
    {caps : List Rat} {fibMax : Rat} {i : Nat} (h3 : i ≠ 3) (h4 : i ≠ 4) :
    bioOpRowWith U L lim caps fibMax i = bioRowWith U L lim caps i := by
  unfold bioOpRowWith; split <;> simp_all

/-- **Canonical operational rows**: tightened limits and caps on the slab, rows 3–4 at
    `fibMax`. Row 2 keeps fiber at `0 kcal/kg` (`bKcalK = bKcalKWith 0`). -/
def bioOpRow (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) :
    Nat → (Nat → BioCommodity → Rat) × Rat :=
  bioOpRowWith BioLinCoeff.bSlabUpper BioLinCoeff.bSlabLower (tightenBioOpLimits lim op)
    (tightenBioCaps caps op.margins.marginCapKg) op.fibMax

/-- Endpoint conditions of the operational rows. -/
def BioOpEndpoints (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) : Prop :=
  BioEndpointsWith (bioOpRow lim caps op) b

/-- **End-to-end bridge.** The operational rows imply portion compliance at every realized lot,
    every `eFib ∈ [0, fibMax]` and every `α ∈ [1 - δ_p, 1 + δ_p]`. -/
theorem bioOpPortion_of_rows {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {b : BioRation} {r : List BioComp} {lys vitA afl don : List Rat} {eFib α : Rat}
    (hop : checkBioOpValid lim caps op = true) (hw : BioWeightsNonneg b)
    (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true) (hlen : b.length = caps.length)
    (hr : RealizesBio b r) (hlys : RealizesTr (·.lysine) b lys)
    (hva : RealizesTr (·.vitA) b vitA) (hafl : RealizesTr (·.aflatoxin) b afl)
    (hdon : RealizesTr (·.don) b don) (he0 : 0 ≤ eFib) (he1 : eFib ≤ op.fibMax)
    (ha0 : 1 - op.deltaP ≤ α) (ha1 : α ≤ 1 + op.deltaP)
    (h : BioRowsHoldWith (bioOpRow lim caps op) b) :
    BioPortionCompliant lim caps op b r lys vitA afl don eFib α := by
  obtain ⟨hlim, _, hspec, _, _⟩ := checkBioOpValid_sound hop
  obtain ⟨_, hd0, hd1, mK, mP, mF, mL, mV, mD, _⟩ := checkBioOpSpecValid_sound hspec
  have hl := hlim
  simp only [checkBioLimitsValid, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hK0⟩, hP0⟩, _⟩, hF0⟩, _⟩, hL0⟩, hV0⟩, hVV⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩ := hl
  have hm : ∀ i, i < 11 → i < bioM b.length := fun i hi => by unfold bioM; omega
  -- Rows other than 3–4 are the Phase 8 rows on the tightened limits and caps.
  have row : ∀ i, i ≠ 3 → i ≠ 4 → i < bioM b.length →
      (bioRowWith BioLinCoeff.bSlabUpper BioLinCoeff.bSlabLower (tightenBioOpLimits lim op)
        (tightenBioCaps caps op.margins.marginCapKg) i).2 ≤
      bIdxSumFrom (bioRowWith BioLinCoeff.bSlabUpper BioLinCoeff.bSlabLower
        (tightenBioOpLimits lim op) (tightenBioCaps caps op.margins.marginCapKg) i).1 0 b :=
    fun i h3 h4 hi => by
      have := h i hi; unfold bioOpRow at this; rw [bioOpRowWith_of_ne h3 h4] at this; exact this
  have r0 := row 0 (by decide) (by decide) (hm 0 (by decide))
  have r1 := row 1 (by decide) (by decide) (hm 1 (by decide))
  have r2 := row 2 (by decide) (by decide) (hm 2 (by decide))
  have r5 := row 5 (by decide) (by decide) (hm 5 (by decide))
  have r6 := row 6 (by decide) (by decide) (hm 6 (by decide))
  have r7 := row 7 (by decide) (by decide) (hm 7 (by decide))
  have r8 := row 8 (by decide) (by decide) (hm 8 (by decide))
  have r9 := row 9 (by decide) (by decide) (hm 9 (by decide))
  have r10 := row 10 (by decide) (by decide) (hm 10 (by decide))
  have r3 := h 3 (hm 3 (by decide))
  have r4 := h 4 (hm 4 (by decide))
  simp only [bioOpRow, bioOpRowWith, bIdxSumFrom_const] at r3 r4
  simp only [bioRowWith, bIdxSumFrom_const, bLinSum_neg] at r0 r1 r2 r5
  simp only [bioRowWith, bIdxSumFrom_const, bLinSum_neg, bLinSum_sub_const, bWeightSum] at r6 r7 r8 r9 r10
  -- The tightened fields.
  have tK : (tightenBioOpLimits lim op).minKcal =
      (lim.minKcal + op.margins.marginKcal) / (1 - op.deltaP) := rfl
  have tP : (tightenBioOpLimits lim op).minProtShare =
      lim.minProtShare + op.margins.marginProtShare := rfl
  have tF : (tightenBioOpLimits lim op).minFatShare =
      lim.minFatShare + op.margins.marginFatShare := rfl
  have tL : (tightenBioOpLimits lim op).minLysineG =
      (lim.minLysineG + op.margins.marginLysineG) / (1 - op.deltaP) := rfl
  have tV : (tightenBioOpLimits lim op).minVitAUg =
      (lim.minVitAUg + op.margins.marginVitAUg) / (1 - op.deltaP) := rfl
  have tVU : (tightenBioOpLimits lim op).maxVitAUg = lim.maxVitAUg / (1 + op.deltaP) := rfl
  have tD : (tightenBioOpLimits lim op).maxDonUg =
      (lim.maxDonUg - op.margins.marginDonUg) / (1 + op.deltaP) := rfl
  have tS : (tightenBioOpLimits lim op).maxSugarKg = lim.maxSugarKg / (1 + op.deltaP) := rfl
  have tR0 : (tightenBioOpLimits lim op).minRationKg = lim.minRationKg := rfl
  have tR1 : (tightenBioOpLimits lim op).maxRationKg = lim.maxRationKg := rfl
  have tM : (tightenBioOpLimits lim op).maxMoisture = lim.maxMoisture := rfl
  rw [tK] at r2; rw [tP] at r3; rw [tF] at r4; rw [tL] at r5; rw [tV] at r6; rw [tVU] at r7
  rw [tD] at r8; rw [tS] at r10; rw [tR0] at r1; rw [tR1] at r0; rw [tM] at r9
  have hP : 0 ≤ lim.minProtShare + op.margins.marginProtShare := by grind
  have hF : 0 ≤ lim.minFatShare + op.margins.marginFatShare := by grind
  -- Energy (row 2, fiber at 0, then up to eFib).
  have k1 := bLinSum_le_bRealSum (k := bKcalK)
    (fun _ _ hc => bSlabLower_le_eval bKcalK hc) b r hw hr
  have k2 := bioOp_fiber_kcal_mono hw hv hr he0
  rw [bKcalKWith_zero] at k2
  have hkcal := bioOp_portion_floor_div (by grind) hd1 (Rat.le_trans r2 (Rat.le_trans k1 k2)) ha0
  -- Shares (rows 3–4 at fibMax, then down to eFib).
  have p1 := bLinSum_le_bRealSum
    (k := bProtShareKWith (lim.minProtShare + op.margins.marginProtShare) op.fibMax)
    (fun _ _ hc => bSlabLower_le_eval _ hc) b r hw hr
  have p2 := bioOp_fiber_prot_mono hw hv hr hP he1
  rw [bRealSum_comb (bProtShareKWith_eval _ eFib)] at p2
  have f1 := bLinSum_le_bRealSum
    (k := bFatShareKWith (lim.minFatShare + op.margins.marginFatShare) op.fibMax)
    (fun _ _ hc => bSlabLower_le_eval _ hc) b r hw hr
  have f2 := bioOp_fiber_fat_mono hw hv hr hF he1
  rw [bRealSum_comb (bFatShareKWith_eval _ eFib)] at f2
  -- Traces.
  have l1 := bTrSum_ge (·.lysine) b lys hw hlys
  have v1 := bTrSum_ge (·.vitA) b vitA hw hva
  have v2 := bTrSum_le (·.vitA) b vitA hw hva
  have d1 := bTrSum_ge (·.don) b don hw hdon
  have d2 := bTrSum_le (·.don) b don hw hdon
  have v0 : 0 ≤ bLinSum (fun s => s.vitA.lo) b :=
    bioOp_bLinSum_nonneg b hw (fun l hl => (bioOp_trace_lo_nonneg (hv l hl)).2.1)
  have d0 : 0 ≤ bLinSum (fun s => s.don.lo) b :=
    bioOp_bLinSum_nonneg b hw (fun l hl => (bioOp_trace_lo_nonneg (hv l hl)).2.2)
  have s0 : 0 ≤ bLinSum (bioRoleInd .sugarStaple) b :=
    bioOp_bLinSum_nonneg b hw (fun l _ => by unfold bioRoleInd; split <;> decide)
  have hlysF := bioOp_portion_floor_div (by grind) hd1 (Rat.le_trans r5 l1) ha0
  have hvmin := bioOp_portion_floor_div (by grind) hd1 (Rat.le_trans r6 v1) ha0
  have hvmax := bioOp_portion_ceil_div (Rat.le_trans v0 v1) hd0
    (Rat.le_trans v2 (bioOp_le_of_neg_le r7)) ha1
  have hdmax := bioOp_portion_ceil_div (Rat.le_trans d0 d1) hd0
    (Rat.le_trans d2 (bioOp_le_of_neg_le r8)) ha1
  have hsug := bioOp_portion_ceil_div s0 hd0 (bioOp_le_of_neg_le r10) ha1
  have m1 := bRealSum_le_bLinSum (k := bMoistureK)
    (fun _ _ hc => bEval_le_slabUpper bMoistureK hc) b r hw hr
  have hcaps : ∀ j < caps.length,
      bWeightAt b j ≤ (tightenBioCaps caps op.margins.marginCapKg).getD j 0 := by
    intro j hj
    have rc := row (j + 11) (by omega) (by omega) (by unfold bioM; omega)
    simp only [bioRowWith] at rc
    rw [bIdxSumFrom_delta] at rc
    simp only [Nat.zero_le, ite_true, Nat.sub_zero] at rc
    unfold bWeightAt; grind
  unfold BioPortionCompliant bWeightSum bRoleSum
  refine ⟨hw, hv, hlen, hcaps, hlys, hva, hafl, hdon, he0, he1, ha0, ha1, r1, by grind, hkcal,
    ?_, ?_, hlysF, hvmin, hvmax, hdmax, by grind, hsug⟩
  · have := Rat.le_trans r3 (Rat.le_trans p1 p2); grind
  · have := Rat.le_trans r4 (Rat.le_trans f1 f2); grind

/-- **Operational slab robustness:** the operational endpoint conditions give universal
    compliance (all lots, all traces, all `eFib ∈ [0, fibMax]`, all `α ∈ [1 - δ_p, 1 + δ_p]`). -/
theorem bioOpSlabRobust {lim : BioLimits} {caps : List Rat} {op : BioOpSpec} {b : BioRation}
    (hop : checkBioOpValid lim caps op = true)
    (hv : ∀ l ∈ b, checkBioCommodityValid lim l.1 = true) (hlen : b.length = caps.length)
    (h : BioOpEndpoints lim caps op b) : BioOpSlabCompliant lim caps op b :=
  fun _ _ _ _ _ _ _ hr hl hva haf hd he0 he1 ha0 ha1 =>
    bioOpPortion_of_rows hop h.1 hv hlen hr hl hva haf hd he0 he1 ha0 ha1 h.2

/-! ## Monotonicity in the operational spec -/

/-- **Guardband monotonicity.** Compliance under `op` implies compliance under every narrower
    spec `op2` (smaller fiber range, smaller portion band, smaller margins). -/
theorem tightenBioOpLimits_monotone {lim : BioLimits} {caps : List Rat} {op op2 : BioOpSpec}
    {b : BioRation} (hlim : checkBioLimitsValid lim = true) (hop : checkBioOpSpecValid op = true)
    (hle : op2.Le op) (h : BioOpSlabCompliant lim caps op b) : BioOpSlabCompliant lim caps op2 b := by
  intro r lys vitA afl don eFib α hr hl hva haf hd he0 he1 ha0 ha1
  obtain ⟨hF, hδ, k2, p2, f2, l2, v2, d2, c2⟩ := hle
  obtain ⟨_, hd0, hd1, mK, _, _, _, _, _, _⟩ := checkBioOpSpecValid_sound hop
  have hK0 : 0 ≤ lim.minKcal := by
    simp only [checkBioLimitsValid, Bool.and_eq_true, decide_eq_true_eq] at hlim; grind
  have hc := h r lys vitA afl don eFib α hr hl hva haf hd he0 (Rat.le_trans he1 hF)
    (by grind) (by grind)
  obtain ⟨hw, hv, hlen, hcaps, hlys', hva', hafl', hdon', _, _, _, _, hm0, hm1, hk, hp, hf, hly,
    hvmin, hvmax, hdn, hmo, hsu⟩ := hc
  have hα : 0 < α := by grind
  have hK : 0 ≤ bRealSum (bKcalKWith eFib) b r := bioOp_nonneg_of_mul hα (by grind)
  refine ⟨hw, hv, hlen, fun j hj => ?_, hlys', hva', hafl', hdon', he0, he1, ha0, ha1, hm0, hm1,
    by grind, ?_, ?_, by grind, by grind, hvmax, by grind, hmo, hsu⟩
  · have := hcaps j hj
    rw [tightenBioCaps_getD] at this ⊢
    split <;> split at this <;> grind
  · have := Rat.mul_le_mul_of_nonneg_right
      (show lim.minProtShare + op2.margins.marginProtShare ≤
        lim.minProtShare + op.margins.marginProtShare by grind) hK
    exact Rat.le_trans this hp
  · have := Rat.mul_le_mul_of_nonneg_right
      (show lim.minFatShare + op2.margins.marginFatShare ≤
        lim.minFatShare + op.margins.marginFatShare by grind) hK
    exact Rat.le_trans this hf

theorem bioOp_margins_monotone {lim : BioLimits} {caps : List Rat} {op op2 : BioOpSpec}
    {b : BioRation} (hlim : checkBioLimitsValid lim = true) (hop : checkBioOpSpecValid op = true)
    (hle : op2.Le op) (h : BioOpSlabCompliant lim caps op b) : BioOpSlabCompliant lim caps op2 b :=
  tightenBioOpLimits_monotone hlim hop hle h

/-- A guardbanded ration also meets the **unbuffered project profile** on the same fiber range
    and portion band. -/
theorem bioOp_unbuffered_of {lim : BioLimits} {caps : List Rat} {op : BioOpSpec} {b : BioRation}
    (hlim : checkBioLimitsValid lim = true) (hop : checkBioOpSpecValid op = true)
    (h : BioOpSlabCompliant lim caps op b) :
    BioOpSlabCompliant lim caps (unbufferedOpSpec op.fibMax op.deltaP) b := by
  obtain ⟨_, _, _, m⟩ := checkBioOpSpecValid_sound hop
  obtain ⟨mK, mP, mF, mL, mV, mD, mC⟩ := m
  exact tightenBioOpLimits_monotone hlim hop
    ⟨Rat.le_refl, Rat.le_refl, mK, mP, mF, mL, mV, mD, mC⟩ h

/-! ## Checkers and verdicts -/

def checkBioOpRationValid (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) :
    Bool :=
  checkBioRationValid lim caps b && checkBioOpValid lim caps op

def checkBioOpSlabRobust (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) :
    Bool :=
  checkBioOpRationValid lim caps op b && checkBioRowsWith (bioOpRow lim caps op) b

theorem checkBioOpSlabRobust_endpoints {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {b : BioRation} (h : checkBioOpSlabRobust lim caps op b = true) :
    BioOpEndpoints lim caps op b := by
  simp only [checkBioOpSlabRobust, checkBioOpRationValid, Bool.and_eq_true] at h
  exact ⟨(checkBioRationValid_sound h.1.1).1, checkBioRowsWith_sound h.2⟩

theorem checkBioOpSlabRobust_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {b : BioRation} (h : checkBioOpSlabRobust lim caps op b = true) :
    BioOpSlabCompliant lim caps op b := by
  have h' := h
  simp only [checkBioOpSlabRobust, checkBioOpRationValid, Bool.and_eq_true] at h'
  have hv := checkBioRationValid_sound h'.1.1
  exact bioOpSlabRobust h'.1.2 hv.2.1 hv.2.2 (checkBioOpSlabRobust_endpoints h)

def evaluateBioOp (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (b : BioRation) :
    Verdict :=
  if checkBioOpRationValid lim caps op b = false then .invalid
  else if checkBioOpSlabRobust lim caps op b = true then .verified
  else .indeterminate

theorem evaluateBioOp_verified_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {b : BioRation} (h : evaluateBioOp lim caps op b = .verified) :
    BioOpSlabCompliant lim caps op b := by
  apply checkBioOpSlabRobust_sound
  unfold evaluateBioOp at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem evaluateBioOp_ne_infeasible (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (b : BioRation) : evaluateBioOp lim caps op b ≠ .infeasible := by
  unfold evaluateBioOp
  split
  · intro h; cases h
  · split <;> (intro h; cases h)

/-! ## Canonical operational LP and bridges -/

/-- **Operational slab LP** (min cost; 18 rows for seven commodities). -/
def buildBioOpSlabLP (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) : BioLP :=
  buildBioLPWith (bioOpRow lim caps op) (·.costPerKg) ss

theorem bioOpSlabLP_feasible_endpoints {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {x : Vec} (hx : ∀ j < (buildBioOpSlabLP lim caps op ss).n, 0 ≤ x j)
    (hAx : ∀ i < (buildBioOpSlabLP lim caps op ss).m, (buildBioOpSlabLP lim caps op ss).b i ≤
      mulVec (buildBioOpSlabLP lim caps op ss).A (buildBioOpSlabLP lim caps op ss).n x i) :
    BioOpEndpoints lim caps op (bioRationOf ss x) :=
  bioLPWith_feasible_endpoints hx hAx

theorem bioOpSlabLP_of_endpoints {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {x : Vec} (h : BioOpEndpoints lim caps op (bioRationOf ss x)) :
    (∀ j < (buildBioOpSlabLP lim caps op ss).n, 0 ≤ x j) ∧
    ∀ i < (buildBioOpSlabLP lim caps op ss).m, (buildBioOpSlabLP lim caps op ss).b i ≤
      mulVec (buildBioOpSlabLP lim caps op ss).A (buildBioOpSlabLP lim caps op ss).n x i :=
  bioLPWith_of_endpoints h

theorem bioOpSlabLP_farkas_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {cert : FarkasCert}
    (h : checkFarkasIneq (buildBioOpSlabLP lim caps op ss).m (buildBioOpSlabLP lim caps op ss).n
      (buildBioOpSlabLP lim caps op ss).A (buildBioOpSlabLP lim caps op ss).b cert = true) :
    ∀ x : Vec, ¬ BioOpEndpoints lim caps op (bioRationOf ss x) :=
  bioLPWith_farkas_sound h

def checkBioOpSlabOptimal (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (cert : PrimalDualCert) : Bool :=
  checkBioOpValid lim caps op &&
    checkBioLPOptimalWith lim caps (bioOpRow lim caps op) (·.costPerKg) ss cert

theorem checkBioOpSlabOptimal_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {cert : PrimalDualCert}
    (h : checkBioOpSlabOptimal lim caps op ss cert = true) :
    BioOpSlabCompliant lim caps op (bioRationOf ss (Vec.ofList cert.primal)) ∧
    cert.primalObj = bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, BioOpEndpoints lim caps op (bioRationOf ss x') →
      bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ≤
        bioLpObj (·.costPerKg) ss x' + cert.epsilon := by
  simp only [checkBioOpSlabOptimal, Bool.and_eq_true] at h
  have hs := checkBioLPOptimalWith_sound h.2
  have hv := checkBioRationValid_sound hs.1
  exact ⟨bioOpSlabRobust h.1 hv.2.1 hv.2.2 hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- Verdict with a Farkas ray, length-guarded on both `xs` and `caps`. -/
def evaluateBioOpWithFarkas (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (xs : List Rat) (ray : FarkasCert) : Verdict :=
  if xs.length != ss.length || caps.length != ss.length then .invalid
  else
    match evaluateBioOp lim caps op (bioRationOf ss (Vec.ofList xs)) with
    | .indeterminate =>
        if checkFarkasIneq (buildBioOpSlabLP lim caps op ss).m (buildBioOpSlabLP lim caps op ss).n
            (buildBioOpSlabLP lim caps op ss).A (buildBioOpSlabLP lim caps op ss).b ray
        then .infeasible
        else .indeterminate
    | v => v

theorem evaluateBioOpWithFarkas_length_mismatch (lim : BioLimits) (caps : List Rat)
    (op : BioOpSpec) (ss : List BioCommodity) (xs : List Rat) (ray : FarkasCert)
    (hlen : xs.length ≠ ss.length ∨ caps.length ≠ ss.length) :
    evaluateBioOpWithFarkas lim caps op ss xs ray = .invalid := by
  unfold evaluateBioOpWithFarkas
  rcases hlen with h | h <;> simp [h]

theorem evaluateBioOpWithFarkas_length {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {xs : List Rat} {ray : FarkasCert}
    (h : evaluateBioOpWithFarkas lim caps op ss xs ray ≠ .invalid) :
    xs.length = ss.length ∧ caps.length = ss.length := by
  by_cases hx : xs.length = ss.length
  · by_cases hc : caps.length = ss.length
    · exact ⟨hx, hc⟩
    · exact absurd (evaluateBioOpWithFarkas_length_mismatch lim caps op ss xs ray (Or.inr hc)) h
  · exact absurd (evaluateBioOpWithFarkas_length_mismatch lim caps op ss xs ray (Or.inl hx)) h

theorem evaluateBioOpWithFarkas_infeasible_sound {lim : BioLimits} {caps : List Rat}
    {op : BioOpSpec} {ss : List BioCommodity} {xs : List Rat} {ray : FarkasCert}
    (h : evaluateBioOpWithFarkas lim caps op ss xs ray = .infeasible) :
    (∀ x : Vec, ¬ BioOpEndpoints lim caps op (bioRationOf ss x)) ∧
    ∀ x : Vec, checkBioOpSlabRobust lim caps op (bioRationOf ss x) = false := by
  have hF : checkFarkasIneq (buildBioOpSlabLP lim caps op ss).m (buildBioOpSlabLP lim caps op ss).n
      (buildBioOpSlabLP lim caps op ss).A (buildBioOpSlabLP lim caps op ss).b ray = true := by
    unfold evaluateBioOpWithFarkas at h
    split at h
    · cases h
    · split at h
      · split at h
        · assumption
        · cases h
      · exact absurd h (evaluateBioOp_ne_infeasible lim caps op _)
  have hno := bioOpSlabLP_farkas_sound hF
  refine ⟨hno, fun x => ?_⟩
  cases hc : checkBioOpSlabRobust lim caps op (bioRationOf ss x) with
  | false => rfl
  | true => exact absurd (checkBioOpSlabRobust_endpoints hc) (hno x)

theorem evaluateBioOpWithFarkas_verified_sound {lim : BioLimits} {caps : List Rat}
    {op : BioOpSpec} {ss : List BioCommodity} {xs : List Rat} {ray : FarkasCert}
    (h : evaluateBioOpWithFarkas lim caps op ss xs ray = .verified) :
    BioOpSlabCompliant lim caps op (bioRationOf ss (Vec.ofList xs)) := by
  apply evaluateBioOp_verified_sound
  unfold evaluateBioOpWithFarkas at h
  split at h
  · cases h
  · split at h
    · split at h <;> cases h
    · assumption

/-! ## Weighed depot (scale) LP -/

/-- Stock-level validity plus a valid operational configuration. -/
def checkBioOpStocksValid (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) : Bool :=
  checkBioStocksValid lim caps ss && checkBioOpValid lim caps op

/-- `Σ_j |A_ij| τ_j` for operational row `i`. -/
def bioOpScaleShift (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (taus : List Rat) (i : Nat) : Rat :=
  vsum ss.length (fun j => qabs (bRowOfFrom (bioOpRow lim caps op i).1 0 ss j) * Vec.ofList taus j)

/-- Shifted right-hand side; a closed position's cap row is raised to `0` when the shifted value
    is not positive (as in `bioScaleRhs`). -/
def bioOpScaleRhs (lim : BioLimits) (caps : List Rat) (op : BioOpSpec) (ss : List BioCommodity)
    (taus : List Rat) (i : Nat) : Rat :=
  if bioClosedRow taus i &&
      decide ((bioOpRow lim caps op i).2 + bioOpScaleShift lim caps op ss taus i ≤ 0) then 0
  else (bioOpRow lim caps op i).2 + bioOpScaleShift lim caps op ss taus i

theorem bioOpScaleRhs_ge (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (taus : List Rat) (i : Nat) :
    (bioOpRow lim caps op i).2 + bioOpScaleShift lim caps op ss taus i ≤
      bioOpScaleRhs lim caps op ss taus i := by
  unfold bioOpScaleRhs
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · exact Rat.le_refl

/-- **Operational weighed depot LP** (per person-day, cost objective). -/
def buildBioOpScaleLP (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (taus : List Rat) : BioLP :=
  ⟨bioM ss.length, ss.length, fun i j => bRowOfFrom (bioOpRow lim caps op i).1 0 ss j,
   bioOpScaleRhs lim caps op ss taus, bRowOfFrom (fun _ s => s.costPerKg) 0 ss⟩

theorem bioOpEndpoints_of_vsum {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {x : Vec} (hx : ∀ j < ss.length, 0 ≤ x j)
    (h : ∀ i < bioM ss.length, (bioOpRow lim caps op i).2 ≤
      vsum ss.length (fun j => bRowOfFrom (bioOpRow lim caps op i).1 0 ss j * x j)) :
    BioOpEndpoints lim caps op (bioRationOf ss x) :=
  bioOpSlabLP_feasible_endpoints hx (fun i hi => by
    simp only [buildBioOpSlabLP, buildBioLPWith, mulVec]
    rw [bioDot_eq_vsum]; exact h i hi)

/-- **Weighing soundness.** A target feasible for the operational scale LP stays universally
    compliant for every non-negative weighing within `± τ j`. -/
theorem bioOpScaleLP_feasible_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {taus : List Rat} {x : Vec}
    (hs : checkBioOpStocksValid lim caps op ss = true)
    (hAx : ∀ i < bioM ss.length, (buildBioOpScaleLP lim caps op ss taus).b i ≤
      mulVec (buildBioOpScaleLP lim caps op ss taus).A ss.length x i) :
    ∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧ x j - Vec.ofList taus j ≤ μ j ∧
        μ j ≤ x j + Vec.ofList taus j) →
      BioOpSlabCompliant lim caps op (bioRationOf ss μ) := by
  intro μ hμ
  simp only [checkBioOpStocksValid, Bool.and_eq_true] at hs
  have hv := checkBioStocksValid_sound hs.1 μ
  apply bioOpSlabRobust hs.2 hv.1 hv.2
  apply bioOpEndpoints_of_vsum (fun j hj => (hμ j hj).1)
  intro i hi
  have r := hAx i hi
  simp only [buildBioOpScaleLP, mulVec] at r
  rw [bioDot_eq_vsum] at r
  have hge := bioOpScaleRhs_ge lim caps op ss taus i
  apply bio_box_row_ge (lo := fun j => x j - Vec.ofList taus j)
    (hi := fun j => x j + Vec.ofList taus j) (fun j hj => (hμ j hj).2)
  have e : vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioOpRow lim caps op i).1 0 ss j)
        (x j - Vec.ofList taus j) (x j + Vec.ofList taus j)) =
      vsum ss.length (fun j => bRowOfFrom (bioOpRow lim caps op i).1 0 ss j * x j) -
        bioOpScaleShift lim caps op ss taus i := by
    unfold bioOpScaleShift
    rw [← vsum_sub]; exact vsum_congr (fun j _ => lowerTerm_sym _ _ _)
  rw [e]; grind

def checkBioOpScaleOptimal (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (cert : PrimalDualCert) : Bool :=
  let lp := buildBioOpScaleLP lim caps op ss depot.taus
  checkBioOpStocksValid lim caps op ss && checkBioDepotValid ss depot &&
    checkPrimalDual lp.m lp.n lp.A lp.b lp.c cert

theorem checkBioOpScaleOptimal_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {depot : BioDepotSpec} {cert : PrimalDualCert}
    (h : checkBioOpScaleOptimal lim caps op ss depot cert = true) :
    (∀ μ : Vec, (∀ j < ss.length, 0 ≤ μ j ∧
        Vec.ofList cert.primal j - Vec.ofList depot.taus j ≤ μ j ∧
        μ j ≤ Vec.ofList cert.primal j + Vec.ofList depot.taus j) →
      BioOpSlabCompliant lim caps op (bioRationOf ss μ)) ∧
    cert.primalObj = bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ∧
    ∀ x' : Vec, (∀ j < ss.length, 0 ≤ x' j) →
      (∀ i < bioM ss.length, (buildBioOpScaleLP lim caps op ss depot.taus).b i ≤
        mulVec (buildBioOpScaleLP lim caps op ss depot.taus).A ss.length x' i) →
      bioLpObj (·.costPerKg) ss (Vec.ofList cert.primal) ≤
        bioLpObj (·.costPerKg) ss x' + cert.epsilon := by
  simp only [checkBioOpScaleOptimal, Bool.and_eq_true] at h
  obtain ⟨⟨hs, _⟩, hpd⟩ := h
  have hp := checkPrimalDual_sound hpd
  exact ⟨bioOpScaleLP_feasible_sound hs hp.2.1, bioPrimalObj_of_check hpd, hp.2.2⟩

/-! ## Operational depot batch sheets (kg per batch) -/

/-- Every operational row at its worst corner of the per-person weighing box. -/
def checkBioOpDepotRows (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  allLt (bioM ss.length) (fun i => decide ((bioOpRow lim caps op i).2 ≤
    vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioOpRow lim caps op i).1 0 ss j)
      (bioDepotLo depot masses j) (bioDepotHi depot masses j))))

/-- Worst-corner slack of operational row `i` (left side minus right-hand side). -/
def bioOpDepotSlack (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) (i : Nat) : Rat :=
  vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioOpRow lim caps op i).1 0 ss j)
    (bioDepotLo depot masses j) (bioDepotHi depot masses j)) - (bioOpRow lim caps op i).2

def checkBioOpDepotInputsValid (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  checkBioDepotInputsValid lim caps ss depot masses && checkBioOpValid lim caps op

/-- Tier 1 (generic): valid inputs and every operational row at the worst weighing. -/
def checkBioOpDepotBatch (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  checkBioOpDepotInputsValid lim caps op ss depot masses &&
    checkBioOpDepotRows lim caps op ss depot masses

def evaluateBioOpDepotBatch (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Verdict :=
  if checkBioOpDepotInputsValid lim caps op ss depot masses = false then .invalid
  else if checkBioOpDepotBatch lim caps op ss depot masses then .verified
  else .indeterminate

theorem evaluateBioOpDepotBatch_length_mismatch (lim : BioLimits) (caps : List Rat)
    (op : BioOpSpec) (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat)
    (hlen : masses.length ≠ ss.length) :
    evaluateBioOpDepotBatch lim caps op ss depot masses = .invalid := by
  unfold evaluateBioOpDepotBatch
  simp [checkBioOpDepotInputsValid, checkBioDepotInputsValid, hlen]

theorem evaluateBioOpDepotBatch_verified_sound {lim : BioLimits} {caps : List Rat}
    {op : BioOpSpec} {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : evaluateBioOpDepotBatch lim caps op ss depot masses = .verified) :
    checkBioOpDepotBatch lim caps op ss depot masses = true := by
  unfold evaluateBioOpDepotBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- **Operational depot soundness.** A passing sheet is universally compliant for every actual
    weighing `m j ∈ [M j - P τ j, M j + P τ j]` kg: every lot, every trace, every
    `eFib ∈ [0, fibMax]` and every recipient portion `α / P` with `α ∈ [1 - δ_p, 1 + δ_p]`.
    Portions assume homogeneous batch mixing (TCB). -/
theorem checkBioOpDepotBatch_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkBioOpDepotBatch lim caps op ss depot masses = true) :
    ∀ m : Vec, (∀ j < ss.length,
        Vec.ofList masses j - depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + depot.batchPersons * Vec.ofList depot.taus j) →
      BioOpSlabCompliant lim caps op (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  intro m hm
  simp only [checkBioOpDepotBatch, checkBioOpDepotInputsValid, checkBioDepotInputsValid,
    checkBioDepotValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, hs⟩, ⟨⟨hP, _⟩, hτ⟩⟩, hbox⟩, _⟩, hop⟩, hrows⟩ := h
  have hb : ∀ j < ss.length, bioDepotLo depot masses j ≤ m j / depot.batchPersons ∧
      m j / depot.batchPersons ≤ bioDepotHi depot masses j :=
    fun j hj => bio_div_box hP (hm j hj).1 (hm j hj).2
  have hv := checkBioStocksValid_sound hs (fun j => m j / depot.batchPersons)
  apply bioOpSlabRobust hop hv.1 hv.2
  apply bioOpEndpoints_of_vsum
  · intro j hj
    have hj' := allLt_sound hbox j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    have := bio_div_nonneg hP hj'.1
    have := (hb j hj).1
    unfold bioDepotLo at this; grind
  · intro i hi
    have r := allLt_sound hrows i hi
    simp only [decide_eq_true_eq] at r
    exact bio_box_row_ge hb r

/-- **Non-vacuity.** A passing sheet lies in its own weighing box with non-negative masses and a
    positive batch total. -/
theorem checkBioOpDepotBatch_nonempty {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkBioOpDepotBatch lim caps op ss depot masses = true) :
    let M := Vec.ofList masses
    0 < vsum ss.length M ∧ ∀ j < ss.length, 0 ≤ M j ∧
      M j - depot.batchPersons * Vec.ofList depot.taus j ≤ M j ∧
      M j ≤ M j + depot.batchPersons * Vec.ofList depot.taus j := by
  intro M
  simp only [checkBioOpDepotBatch, checkBioOpDepotInputsValid, checkBioDepotInputsValid,
    checkBioDepotValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, ⟨⟨hP, _⟩, hτ⟩⟩, hbox⟩, hpos⟩, _⟩, _⟩ := h
  refine ⟨hpos, fun j hj => ?_⟩
  have hj' := allLt_sound hbox j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
  have h0 : 0 ≤ depot.batchPersons * Vec.ofList depot.taus j :=
    Rat.mul_nonneg (Rat.le_of_lt hP) (bioOfList_nonneg hτ j)
  exact ⟨by grind, by grind, by grind⟩

/-! ## Deployable operational scale optimum -/

/-- Operational scale optimum that is deployable: optimal, positive total mass, `τ j ≤ x j` on
    every position and `x j = 0` on every closed (`τ j = 0`) position. -/
def checkBioOpScaleDeployable (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (cert : PrimalDualCert) : Bool :=
  checkBioOpScaleOptimal lim caps op ss depot cert &&
    decide (0 < vsum ss.length (Vec.ofList cert.primal)) &&
    allLt ss.length (fun j => decide (Vec.ofList depot.taus j ≤ Vec.ofList cert.primal j) &&
      (decide (Vec.ofList depot.taus j ≠ 0) || decide (Vec.ofList cert.primal j = 0)))

/-- **Deployability bridge.** A deployable operational scale optimum gives the depot sheet
    `P · x` (`bioScaleSheet`, built over `List.range n`) that passes `checkBioOpDepotBatch`, so
    every physical weighing within `± P τ j` is universally compliant for every recipient. -/
theorem checkBioOpScaleDeployable_implies_depot {lim : BioLimits} {caps : List Rat}
    {op : BioOpSpec} {ss : List BioCommodity} {depot : BioDepotSpec} {cert : PrimalDualCert}
    (h : checkBioOpScaleDeployable lim caps op ss depot cert = true) :
    checkBioOpDepotBatch lim caps op ss depot (bioScaleSheet depot ss.length cert) = true ∧
    ∀ m : Vec, (∀ j < ss.length,
        depot.batchPersons * Vec.ofList cert.primal j -
            depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ depot.batchPersons * Vec.ofList cert.primal j +
            depot.batchPersons * Vec.ofList depot.taus j) →
      BioOpSlabCompliant lim caps op (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  simp only [checkBioOpScaleDeployable, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hopt, hsum⟩, hdom⟩ := h
  simp only [checkBioOpScaleOptimal, checkBioOpStocksValid, Bool.and_eq_true] at hopt
  obtain ⟨⟨⟨hs, hop⟩, hd⟩, hpd⟩ := hopt
  have hd' := hd
  simp only [checkBioDepotValid, Bool.and_eq_true, decide_eq_true_eq] at hd'
  have hP : 0 < depot.batchPersons := hd'.1.1
  have hp := checkPrimalDual_sound hpd
  have hx : ∀ j < ss.length,
      Vec.ofList (bioScaleSheet depot ss.length cert) j / depot.batchPersons =
        Vec.ofList cert.primal j := fun j hj => by
    rw [bioScaleSheet_get hj]; exact bio_mul_div_cancel hP
  have hbox : checkBioMassBox ss depot (bioScaleSheet depot ss.length cert) = true := by
    unfold checkBioMassBox
    apply bio_allLt_of
    intro j hj
    have hdj := allLt_sound hdom j hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdj ⊢
    rw [bioScaleSheet_get hj]
    refine ⟨Rat.mul_le_mul_of_nonneg_left hdj.1 (Rat.le_of_lt hP), ?_⟩
    rcases hdj.2 with h0 | h0
    · exact Or.inl h0
    · right; rw [h0]; grind
  have hpos : 0 < vsum ss.length (Vec.ofList (bioScaleSheet depot ss.length cert)) := by
    have e : vsum ss.length (Vec.ofList (bioScaleSheet depot ss.length cert)) =
        depot.batchPersons * vsum ss.length (Vec.ofList cert.primal) := by
      rw [← vsum_smul]; exact vsum_congr (fun j hj => bioScaleSheet_get hj)
    rw [e]; exact Rat.mul_pos hP hsum
  have hrows :
      checkBioOpDepotRows lim caps op ss depot (bioScaleSheet depot ss.length cert) = true := by
    unfold checkBioOpDepotRows
    apply bio_allLt_of
    intro i hi
    simp only [decide_eq_true_eq]
    have r := hp.2.1 i hi
    simp only [buildBioOpScaleLP, mulVec] at r
    rw [bioDot_eq_vsum] at r
    have hge := bioOpScaleRhs_ge lim caps op ss depot.taus i
    have e : vsum ss.length (fun j => lowerTerm (bRowOfFrom (bioOpRow lim caps op i).1 0 ss j)
          (bioDepotLo depot (bioScaleSheet depot ss.length cert) j)
          (bioDepotHi depot (bioScaleSheet depot ss.length cert) j)) =
        vsum ss.length (fun j =>
            bRowOfFrom (bioOpRow lim caps op i).1 0 ss j * Vec.ofList cert.primal j) -
          bioOpScaleShift lim caps op ss depot.taus i := by
      unfold bioOpScaleShift
      rw [← vsum_sub]
      apply vsum_congr
      intro j hj
      simp only [bioDepotLo, bioDepotHi]
      rw [hx j hj]
      exact lowerTerm_sym _ _ _
    rw [e]; grind
  have hb : checkBioOpDepotBatch lim caps op ss depot (bioScaleSheet depot ss.length cert) =
      true := by
    simp only [checkBioOpDepotBatch, checkBioOpDepotInputsValid, checkBioDepotInputsValid,
      Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨bioScaleSheet_length depot ss.length cert, hs⟩, hd⟩, hbox⟩, hpos⟩, hop⟩, hrows⟩
  refine ⟨hb, fun m hm => checkBioOpDepotBatch_sound hb m (fun j hj => ?_)⟩
  rw [bioScaleSheet_get hj]; exact hm j hj

/-! ## Designated operational depot sheet (Tier 2)

Bound to `sphere2018BioLimits` (550 µg RAE), `resilientCaps`, `resilientDepot` and
`defaultBioOpSpec`, with the canonical role order, distinct non-blank trimmed names and the
0.1 kg grid. -/

def isDesignatedOpCaps (caps : List Rat) : Bool := decide (caps = resilientCaps)
def isDesignatedOpDepot (depot : BioDepotSpec) : Bool := decide (depot = resilientDepot)
def isDesignatedOpSpec (op : BioOpSpec) : Bool := decide (op = defaultBioOpSpec)

theorem isDesignatedOpCaps_sound {caps : List Rat} (h : isDesignatedOpCaps caps = true) :
    caps = resilientCaps := of_decide_eq_true h
theorem isDesignatedOpDepot_sound {depot : BioDepotSpec} (h : isDesignatedOpDepot depot = true) :
    depot = resilientDepot := of_decide_eq_true h
theorem isDesignatedOpSpec_sound {op : BioOpSpec} (h : isDesignatedOpSpec op = true) :
    op = defaultBioOpSpec := of_decide_eq_true h

theorem defaultBioOpSpec_values :
    defaultBioOpSpec.fibMax = 2000 ∧ defaultBioOpSpec.deltaP = 1/20 ∧
    defaultBioOpSpec.margins = ⟨25, 1/200, 1/200, 0, 20, 3, 1/200⟩ := ⟨rfl, rfl, rfl⟩

theorem resilientDepot_values :
    resilientDepot.batchPersons = 1000 ∧
    resilientDepot.taus = [1/1000, 1/1000, 1/1000, 1/5000, 0, 1/50000, 1/5000] := ⟨rfl, rfl⟩

/-- Tier 2. Names are trimmed of ASCII whitespace only (`bioTrimName`, kept reducible for the
    kernel), so a direct record with a Unicode-blank name (e.g. U+00A0) is not rejected here;
    Unicode name hygiene is enforced at CSV ingestion (`validate_bio_csv`). -/
def checkDesignatedOpDepotBatch (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Bool :=
  isDesignatedSphere2018Limits lim && isDesignatedOpCaps caps && isDesignatedOpDepot depot &&
    isDesignatedOpSpec op && isCanonicalBioRoles ss && checkBioNamesTrimmedDistinct ss &&
    checkBioOnGrid 10 masses && checkBioOpDepotBatch lim caps op ss depot masses

/-- `.invalid` whenever an input or any designation precondition fails. -/
def evaluateDesignatedOpDepotBatch (lim : BioLimits) (caps : List Rat) (op : BioOpSpec)
    (ss : List BioCommodity) (depot : BioDepotSpec) (masses : List Rat) : Verdict :=
  if !checkBioOpDepotInputsValid lim caps op ss depot masses ||
      !isDesignatedSphere2018Limits lim || !isDesignatedOpCaps caps ||
      !isDesignatedOpDepot depot || !isDesignatedOpSpec op || !isCanonicalBioRoles ss ||
      !checkBioNamesTrimmedDistinct ss || !checkBioOnGrid 10 masses then .invalid
  else if checkDesignatedOpDepotBatch lim caps op ss depot masses then .verified
  else .indeterminate

theorem evaluateDesignatedOpDepotBatch_length {lim : BioLimits} {caps : List Rat}
    {op : BioOpSpec} {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (hlen : masses.length ≠ ss.length) :
    evaluateDesignatedOpDepotBatch lim caps op ss depot masses = .invalid := by
  unfold evaluateDesignatedOpDepotBatch
  simp [checkBioOpDepotInputsValid, checkBioDepotInputsValid, hlen]

theorem checkDesignatedOpDepotBatch_sound {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkDesignatedOpDepotBatch lim caps op ss depot masses = true) :
    lim = sphere2018BioLimits ∧ caps = resilientCaps ∧ depot = resilientDepot ∧
    op = defaultBioOpSpec ∧ isCanonicalBioRoles ss = true ∧ ss.length = 7 ∧
    checkBioNamesTrimmedDistinct ss = true ∧ checkBioOnGrid 10 masses = true ∧
    ∀ m : Vec, (∀ j < ss.length,
        Vec.ofList masses j - depot.batchPersons * Vec.ofList depot.taus j ≤ m j ∧
        m j ≤ Vec.ofList masses j + depot.batchPersons * Vec.ofList depot.taus j) →
      BioOpSlabCompliant lim caps op (bioRationOf ss (fun j => m j / depot.batchPersons)) := by
  simp only [checkDesignatedOpDepotBatch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hc⟩, hd⟩, ho⟩, hr⟩, hn⟩, hg⟩, hb⟩ := h
  exact ⟨isDesignatedSphere2018Limits_sound hl, isDesignatedOpCaps_sound hc,
    isDesignatedOpDepot_sound hd, isDesignatedOpSpec_sound ho, hr, isCanonicalBioRoles_length hr,
    hn, hg, checkBioOpDepotBatch_sound hb⟩

theorem checkDesignatedOpDepotBatch_length {lim : BioLimits} {caps : List Rat} {op : BioOpSpec}
    {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : checkDesignatedOpDepotBatch lim caps op ss depot masses = true) :
    masses.length = ss.length := by
  simp only [checkDesignatedOpDepotBatch, checkBioOpDepotBatch, checkBioOpDepotInputsValid,
    checkBioDepotInputsValid, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.1.1.1.1.1.1

theorem evaluateDesignatedOpDepotBatch_verified_sound {lim : BioLimits} {caps : List Rat}
    {op : BioOpSpec} {ss : List BioCommodity} {depot : BioDepotSpec} {masses : List Rat}
    (h : evaluateDesignatedOpDepotBatch lim caps op ss depot masses = .verified) :
    checkDesignatedOpDepotBatch lim caps op ss depot masses = true := by
  unfold evaluateDesignatedOpDepotBatch at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

end RobustFormulation
