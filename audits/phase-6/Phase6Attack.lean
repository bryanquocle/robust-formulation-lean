import RobustFormulation.Phase6Regressions

namespace RobustFormulation.GateSix
open Phase6Witnesses
set_option maxHeartbeats 16000000

def raw := streams5[0]'(by decide)
def skim := streams5[1]'(by decide)
def cream := streams5[2]'(by decide)
def conc := streams5[3]'(by decide)
def powder := streams5[4]'(by decide)
def verdict (ss : List DairyStream) (m : List Rat) :=
  evaluateDesignatedDairyBatch Ldairy ss defaultDairyScale m
def inside (b m : List Rat) : Bool :=
  b.length == 5 && m.length == 5 && allLt 5 (fun i =>
    decide (qabs (Vec.ofList m i - Vec.ofList b i) ≤
      defaultDairyScale.batchMassKg * Vec.ofList defaultDairyScale.taus i))
def fat (m : List Rat) := dRealSum dairyFatK (dairyBatchBlend streams5 m) caseBLot
example : checkNominalDairyInSlab streams5 caseBLot = true := caseB_lot_admissible

-- P6-01. A stream permutation moves the zero-error slot from powder to cream.
def ordered : List Rat := [9206,747,19,18,10]
def permuted := [raw,skim,powder,conc,cream]
def rearranged : List Rat := [9206,747,10,18,19]
def actual : List Rat := [9196,757,17,20,10]
example : verdict permuted rearranged = .verified ∧
    verdict streams5 ordered = .indeterminate ∧
    inside ordered actual = true ∧ fat actual = 648701/20000000 ∧
    fat actual < Ldairy.minFat := by decide +kernel

-- Consistent splits and a name with trailing space can occupy the fifth slot.
def splitMass : List Rat := [9387,482,5,26,100]
example : verdict [raw,skim,cream,conc,skim] splitMass = .verified ∧
    verdict [raw,skim,cream,conc,{ skim with name := "raw_milk " }] splitMass = .verified ∧
    verdict [raw,skim,cream,conc,{ skim with name := "raw_milk" }] splitMass = .invalid := by
  decide +kernel

-- P6-02. A Python-only misspelling has no Lean constructor. Compare water with a legal tag.
def diluted : List Rat := [9387,562,5,36,10]
def last (s : DairyStream) := [raw,skim,cream,conc,s]
def wetPowder := { addedWaterStream with role := DairyRole.nfdm }
example : verdict (last addedWaterStream) diluted = .indeterminate ∧
    checkDairyLineValid (wetPowder,1/1000) = true ∧
    verdict (last wetPowder) diluted = .verified ∧
    dairyRoleSum .addedWater (dairyBatchBlend (last wetPowder) diluted) = 0 ∧
    wetPowder.water.lo = 1 := by decide +kernel

-- P6-03. Zero-error generic scale versus the fixed designation.
def risky : List Rat := [9386,583,5,26,0]
def zero : DairyScaleSpec := ⟨10000,[0,0,0,0,0]⟩
def miss : List Rat := [9376,593,3,28,0]
example : evaluateDairyBatch Ldairy streams5 zero risky = .verified ∧
    evaluateDesignatedDairyBatch Ldairy streams5 zero risky = .invalid ∧
    verdict streams5 risky = .indeterminate ∧ inside risky miss = true ∧
    fat miss = 649933/20000000 ∧ fat miss < Ldairy.minFat := by decide +kernel
def relaxed := { Ldairy with minFat := 32/1000, minTotalSolids := 119/1000 }
example : evaluateDesignatedDairyBatch relaxed streams5 defaultDairyScale risky =
    .verified := by decide +kernel

-- P6-04. Python Decimal context can erase this positive closure error.
def drift : Rat := 1 / (10^31)
def off : DairyComp := ⟨37/1000 + drift,173/2000,1753/2000⟩
def point : DairyStream :=
  { raw with fat := ⟨off.fat,off.fat⟩, msnf := ⟨off.msnf,off.msnf⟩,
             water := ⟨off.water,off.water⟩ }
example : off.fat + off.msnf + off.water = 1 + drift ∧
    raw.fat.lo ≤ off.fat ∧ off.fat ≤ raw.fat.hi ∧ checkInDairySlab off raw = false ∧
    checkNominalDairyInSlab streams5 (off :: nomsDairy.tail) = false ∧
    checkSlabBoxValid point.toSlabBox = false := by decide +kernel

-- P6-05. The fifth device has zero error even when its chute is used.
def openChute : List Rat := [9387,582,5,25,1]
def oneKg : DairyScaleSpec := ⟨10000,[1/1000,1/1000,2/10000,2/10000,1/10000]⟩
def low : List Rat := [9377,592,3,28,0]
def beyond : List Rat := [9377,592,1499/500,28,0]
example : verdict streams5 openChute = .verified ∧
    evaluateDairyBatch Ldairy streams5 oneKg openChute = .indeterminate ∧
    inside siloSheet low = true ∧ fat low = 650001/20000000 ∧
    (fat low - Ldairy.minFat) * 10000 = 1/2000 ∧
    inside siloSheet beyond = false ∧ fat beyond = 8124993/249999950 ∧
    fat beyond < Ldairy.minFat := by decide +kernel

-- P6-06. The actual nominal/slab distinction for Case B.
example : dRealSum dairyFatK slabBlend caseBLot = 13/400 ∧
    dRealSum dairyFatK (dairyBlendOf streams5 (Vec.ofList nominalCert.primal)) caseBLot =
      1847203/61068000 := by decide +kernel
def withWater : DairyScaleSpec := ⟨10000,defaultDairyScale.taus ++ [1/10000]⟩
example : (buildDairyScaleLP Ldairy streams6 withWater.taus).b 2 = 1/10000 ∧
    (buildDairySlabLP Ldairy streams6).b 2 = 0 ∧
    evaluateDairyBatch Ldairy streams6 withWater (siloSheet ++ [0]) = .indeterminate := by
  decide +kernel

-- Controls. An equality slab touching only the upper corner is a singleton.
def touch : DairyStream := { raw with fat := ⟨0,37/1000⟩, msnf := ⟨0,173/2000⟩,
                                      water := ⟨0,1753/2000⟩ }
def k : DairyLinCoeff := ⟨-5/2,7/3,0⟩
def v : DairyComp := ⟨37/1000,173/2000,1753/2000⟩
example : checkDairyLineValid (touch,1) = true ∧ checkInDairySlab v touch = true ∧
    k.dSlabUpper touch = k.eval v ∧ k.dSlabLower touch = k.eval v ∧
    dairyTsK.dSlabLower raw = 1 - raw.water.hi ∧
    dairyTsK.dSlabUpper raw = 1 - raw.water.lo := by decide +kernel
example : checkDesignatedDairyPoR slabCert slabCert = false ∧
    checkDesignatedDairyPoR slabCert { nominalCert with epsilon := 1/1000 } = false ∧
    evaluateDairyWithFarkas LcaseC streams3 [1,0,0] ⟨caseCRay.ray.tail⟩ = .indeterminate ∧
    evaluateDairyWithFarkas LcaseC streams3 [1,0,0] ⟨caseCRay.ray ++ [0]⟩ = .indeterminate ∧
    evaluateDairyWithFarkas LcaseC streams3 [0,0,0] caseCRay = .invalid := by decide +kernel
example : checkDairyOnGrid 1 [1/2] = false ∧
    verdict streams5 [18773/2,1165/2,5,26,0] = .invalid := by decide +kernel

-- P6-07. The literal produced for a second, distinct CSV identifier.
def asEmitted := { raw with name := "raw\x5fmilk" }
def asIntended := { raw with name := "raw\\x5fmilk" }
example : asIntended.name ≠ raw.name ∧ asEmitted = raw ∧
    verdict (last asEmitted) [9287,582,5,26,100] = .verified := by decide +kernel

-- Cross-check a closed powder chute and the very small lower fat margin.
def openLow : List Rat := [9377,592,3,27,2]
example : allLt 5 (fun j => decide (qabs (Vec.ofList openLow j - Vec.ofList openChute j)
    ≤ oneKg.batchMassKg * Vec.ofList oneKg.taus j)) = true ∧
    fat openLow < Ldairy.minFat := by decide +kernel

-- Same positional error with the original NFDM chute physically closed.
example : verdict permuted [9280,667,0,40,13] = .verified ∧
    verdict streams5 [9280,667,13,40,0] = .indeterminate ∧
    inside [9280,667,13,40,0] [9270,677,11,42,0] = true ∧
    fat [9270,677,11,42,0] = 648971/20000000 ∧
    fat [9270,677,11,42,0] < Ldairy.minFat := by decide +kernel

end RobustFormulation.GateSix
