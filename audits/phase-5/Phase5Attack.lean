import RobustFormulation.Phase5Regressions

namespace RobustFormulation.GateThree
open Witnesses Phase5Witnesses
set_option maxHeartbeats 16000000

-- P5-01. Python preflight accepts an understated error budget on a failing sheet.
def risky : List Rat := [408/10,327/10,217/10,17/10,8/5,3/2]
def tiny : ScaleSpec := { defaultScale with batchMassKg := 1 }
def neg : ScaleSpec := { defaultScale with taus := defaultScale.taus.map (fun t => -t) }
example : checkPlantRows L ings5 tiny risky = true ∧
    evaluatePlantBatch L ings5 tiny risky = .invalid ∧
    checkPlantRows L ings5 neg risky = true ∧
    evaluatePlantBatch L ings5 neg risky = .invalid ∧
    evaluatePlantBatch L ings5 defaultScale risky = .indeterminate := by decide +kernel

def weighed : List Rat := [4075/100,3275/100,2165/100,169/100,159/100,149/100]
def within (b m : List Rat) (s : ScaleSpec) : Bool :=
  allLt b.length (fun i => decide (qabs (Vec.ofList m i - Vec.ofList b i) ≤
    s.batchMassKg * Vec.ofList s.taus i))
def lot : List Comp :=
  [⟨22/100,61/100,16/100,0⟩, ⟨53/100,37/100,9/100,0⟩, ⟨0,1,0,0⟩,
   ⟨15/1000,6/100,88/100,1/100⟩, ⟨0,0,0,1⟩, ⟨3/100,8/100,6/100,1/10⟩]
def total (k : IngredientBox → LinCoeff) (b : List Rat) :=
  realSum k (batchBlend ings5 b).toBlend lot
example : within risky weighed defaultScale = true ∧
    checkNominalSlabInBox ings5 lot = true ∧
    total fatK weighed / L.cookYield.lo = 527851/1758592 ∧
    total fatK weighed / L.cookYield.lo > L.maxFat := by decide +kernel

def beef : SlabIngredientBox := ings5[0]'(by decide)
def clash := ings5 ++ [{ beef with residual := ⟨9/1000,12/1000⟩ }]
def seven : ScaleSpec := { defaultScale with taus := defaultScale.taus ++ [0] }
example : checkSlabLineValid (clash[6]'(by decide),0) = true ∧
    evaluatePlantBatch L clash seven (batch1 ++ [0]) = .invalid := by decide +kernel

-- P5-02. Fractions survive resizing. Absolute errors do not.
def ten : ScaleSpec := { defaultScale with batchMassKg := 10 }
def device : ScaleSpec := { ten with taus := ten.taus.map (fun t => t * 10) }
def small := batch1.map (fun m => m / 10)
def actual : List Rat := [409/100,326/100,217/100,17/100,16/100,16/100]
def spice (m : List Rat) := roleSum .seasoning (batchBlend ings5 m).toBlend
example : checkScaleSlabOptimal L ings5 ten scaleCert = true ∧
    evaluatePlantBatch L ings5 ten small = .verified ∧
    evaluatePlantBatch L ings5 device small = .indeterminate ∧
    within small actual device = true ∧ within small actual ten = false ∧
    spice actual = 16/1001 ∧ spice actual > L.seasoningTarget + ten.seasoningBand := by
  decide +kernel
def fine : List Rat := [40901/1000,32599/1000,217/10,17/10,8/5,3/2]
example : evaluatePlantBatch L ings5 defaultScale fine = .verified ∧
    (40901 : Nat) % 100 ≠ 0 := by decide +kernel
def lowSpice : List Rat := [409/10,163/5,217/10,17/10,8/5,149/100]
example : within batch1 lowSpice defaultScale = true ∧ spice lowSpice = 149/9999 ∧
    spice lowSpice < L.seasoningTarget ∧
    L.seasoningTarget - defaultScale.seasoningBand ≤ spice lowSpice := by decide +kernel

-- P5-03. Negative lower endpoint can reject an entire nonnegative physical box.
def split := ings5 ++ [beef]
def moved : ScaleSpec := { defaultScale with taus := [0,5/10000,5/10000,1/10000,1/10000,1/10000,5/10000] }
def splitCert : PrimalDualCert := { scaleCert with primal := scaleCert.primal ++ [0] }
example : checkScaleSlabOptimal L split moved splitCert = true ∧
    Vec.ofList splitCert.primal 6 < Vec.ofList moved.taus 6 := by decide +kernel
def zeroLine : ScaleSpec := { defaultScale with taus := [0,0,0,0,0,0,6/1000] }
def halfLine : ScaleSpec := { defaultScale with taus := [0,0,0,0,0,0,3/1000] }
-- Recenter only the row test, keeping B = 100 and exact first six masses.
example : evaluatePlantBatch L split zeroLine (batch1 ++ [0]) = .indeterminate ∧
    checkPlantRows L split halfLine (batch1 ++ [3/10]) = true ∧
    (3/10 : Rat) - halfLine.batchMassKg * Vec.ofList halfLine.taus 6 = 0 ∧
    (3/10 : Rat) + halfLine.batchMassKg * Vec.ofList halfLine.taus 6 =
      zeroLine.batchMassKg * Vec.ofList zeroLine.taus 6 := by decide +kernel
example : (3/125 : Rat) - (16/100 - 69/625) * (6/10) < 0 := by decide +kernel

-- P5-04. A changed residual_nom can disagree with closure while the slab stays fixed.
def measured (c : Comp) := c.fat + c.moisture + c.protein + c.salt
def nomBeef := noms5[0]'(by decide)
example : checkNominalSlabInBox ings5 noms5 = true ∧
    beef.residual.lo ≤ 12/1000 ∧ 12/1000 ≤ beef.residual.hi ∧
    measured nomBeef + 12/1000 = 501/500 := by decide +kernel

-- P5-05. Published rounded averages are a stress input, not a single measured lot.
def avg : Comp := ⟨194/1000,628/1000,175/1000,0⟩
example : checkInBox avg beef.ing = true ∧ 1 - measured avg = 3/1000 ∧
    checkNominalSlabInBox [beef] [avg] = false ∧
    beef.residual.lo ≤ 828/100000 ∧ 828/100000 ≤ beef.residual.hi := by decide +kernel
def wider := widened5[0]'(by decide)
def extra := { wider with residual := ⟨8/1000,13/1000⟩ }
example : (proteinK wider.ing).slabLower wider = 128/1000 ∧
    (proteinK extra.ing).slabLower extra = 127/1000 ∧
    evaluateSlab L (slabBlendOf (extra :: widened5.tail) (Vec.ofList rescueCert.primal))
      = .indeterminate := by decide +kernel

-- C5. One common lot attains all row 13 coefficients, even for the non-meat lines.
def c5lot : List Comp :=
  [⟨22/100,692/1000,8/100,0⟩, ⟨53/100,412/1000,5/100,0⟩, ⟨0,1,0,0⟩,
   ⟨15/1000,6/100,89/100,1/100⟩, ⟨0,0,0,1⟩, ⟨3/100,8/100,8/100,1/10⟩]
example : checkNominalSlabInBox widenedC5 c5lot = true ∧
    checkNominalSlabInBox widened5 c5lot = false ∧
    (widenedC5.zip c5lot).all (fun p =>
      decide ((branch2K p.1.ing).eval p.2 = (branch2K p.1.ing).slabUpper p.1)) = true := by
  decide +kernel

-- P5-06. Fixed yield, reallocate a small amount of modeled water loss to solids.
def y := L.cookYield.hi
def combo (fatLoss protLoss : Rat) :=
  (total fatK batch1 - fatLoss) / y +
  addedWater318 (total moistureK batch1 + fatLoss + protLoss)
    (total proteinK batch1 - protLoss) (total group2ProteinK batch1) y L.group2Allowance
example : total proteinK batch1 = 11064/100000 ∧
    total proteinK batch1 / y ≥ L.minProtein ∧
    (total proteinK batch1 - 3/10000) / y < L.minProtein ∧
    combo (3/10000) 0 = combo 0 0 ∧
    combo 0 (3/10000) = combo 0 0 + 5 * (3/10000) / y := by decide +kernel

-- Negative controls for guard, certificate and binding attacks.
def inverted := { defaultMargins with saltLoMargin := 1/100 }
def below := { defaultMargins with fatMargin := 31/100 }
example : checkMarginsNonneg inverted = true ∧ checkMarginsNonneg below = true ∧
    evaluatePlantBatch (tightenLimits L inverted) ings5 defaultScale batch2 = .invalid ∧
    evaluatePlantBatch (tightenLimits L below) ings5 defaultScale batch2 = .invalid := by
  decide +kernel
example : evaluateSlabWithFarkas L widenedC5 rescueCert.primal ⟨caseC5Ray.ray.tail⟩ =
      .indeterminate ∧
    evaluateSlabWithFarkas L widenedC5 rescueCert.primal ⟨caseC5Ray.ray ++ [0]⟩ =
      .indeterminate ∧
    evaluateSlabWithFarkas L widenedC5 rescueCert.primal ⟨caseC5Ray.ray.map (fun t => -t)⟩ =
      .indeterminate ∧
    evaluateSlabWithFarkas L widenedC5 (List.replicate 6 0) caseC5Ray = .invalid ∧
    evaluateSlabWithFarkas L ings5 slabCert.primal ⟨[]⟩ = .verified := by decide +kernel
example : checkDesignatedSlabPoR slabCert slabCert = false ∧
    checkDesignatedSlabPoR slabCert { slabNominalCert with epsilon := 1/100 } = false ∧
    checkScaleSlabOptimal L ings5 { defaultScale with taus := [] } scaleCert = false := by
  decide +kernel

def dim0 : SlabBox 0 := ⟨fun _ => 7, fun _ => -3, 0, 0⟩
example : ∃ c, dim0.InSlab c := exists_inSlab (checkSlabBoxValid_sound (by decide +kernel))
example : checkSlabBoxValid (n := 0) { dim0 with sumLo := 1, sumHi := 1 } = false ∧
    slabUpper 0 (fun _ => -9) dim0 = 0 ∧ slabLower 0 (fun _ => -9) dim0 = 0 := by decide +kernel
def face : SlabBox 3 := ⟨fun _ => 0, fun _ => 1, 3/2, 3/2⟩
def signed := Vec.ofList [7/3,-5/2,0]
def hiPoint := Vec.ofList [1,0,1/2]
def loPoint := Vec.ofList [0,1,1/2]
example : face.InSlab hiPoint ∧ face.InSlab loPoint := by
  constructor <;> constructor
  · intro i h
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
  · intro i h
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  · decide +kernel
example : slabUpper 3 signed face = dot 3 signed hiPoint ∧
    slabLower 3 signed face = dot 3 signed loPoint := by decide +kernel

-- P5-01 extreme sign reversal. The real public checker rejects it.
def reversedScale := { defaultScale with taus := List.replicate 6 (-1) }
example : checkPlantRows L ings5 reversedScale Phase5Regressions.meatlessSlurry = true ∧
    evaluatePlantBatch L ings5 reversedScale Phase5Regressions.meatlessSlurry = .invalid := by
  decide +kernel

-- P5-07. Direct application of a signed record relaxes two binding rows.
def relax : MarginSpec := ⟨-1/1000,0,-1/1000,0,0,0,0⟩
example : checkMarginsNonneg relax = false ∧
    evaluatePlantBatch (tightenLimits L relax) ings5 defaultScale risky = .verified ∧
    evaluatePlantBatch L ings5 defaultScale risky = .indeterminate := by decide +kernel

-- The C5 ray also uses salt row 18. A different admissible lot attains that row.
def salty : List Comp :=
  [⟨22/100,692/1000,8/100,0⟩, ⟨53/100,412/1000,5/100,0⟩, ⟨0,1,0,0⟩,
   ⟨15/1000,6/100,88/100,15/1000⟩, ⟨0,0,0,1⟩, ⟨3/100,8/100,6/100,12/100⟩]
example : checkNominalSlabInBox widenedC5 salty = true ∧
    (widenedC5.zip salty).all (fun p =>
      decide ((saltK p.1.ing).eval p.2 = (saltK p.1.ing).slabUpper p.1)) = true := by
  decide +kernel

end RobustFormulation.GateThree
