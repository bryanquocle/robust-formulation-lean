import RobustFormulation.Phase7Regressions

namespace RobustFormulation.GateSeven
open Phase7Witnesses
set_option maxHeartbeats 16000000

def oats := bars7[0]'(by decide)
def salt := bars7[6]'(by decide)
def designated (ss : List CpgIngredient) (m : List Rat) :=
  evaluateDesignatedCpgBatch Lcpg ss defaultCpgScale m
def inside (b m : List Rat) := b.length == 7 && m.length == 7 &&
  allLt 7 (fun i => decide (qabs (Vec.ofList b i - Vec.ofList m i) ≤
    defaultCpgScale.batchMassKg * Vec.ofList defaultCpgScale.taus i))
def serving (k : CpgLinCoeff) (m : List Rat) (r : List CpgComp) :=
  40 * gRealSum k (cpgBatchBlend bars7 m) r

-- P7-01. Python accepts a spurious eighth field. Lean's seven-field projection is empty.
def drySalt := { salt with moisture := ⟨0,0⟩ }
def risky : List Rat := [2904/10,173/10,393/10,288/10,106/10,111,26/10]
def miss : List Rat := [2899/10,178/10,398/10,283/10,101/10,1115/10,265/100]
def lowLots : List CpgNom := [
  ⟨⟨53/1000,3/250,14/125,147/250,1/25,3/50,23/200⟩,1/10000⟩,
  ⟨⟨0,0,0,2/25,43/50,0,9/200⟩,1/2000⟩,
  ⟨⟨0,0,1/100,1/25,1/50,21/25,13/200⟩,1/2500⟩,
  ⟨⟨1/20,9/100,17/100,51/200,7/100,53/200,9/200⟩,1/5000⟩,
  ⟨⟨99/200,9/200,7/40,1/8,3/200,17/200,3/100⟩,1/5000⟩,
  ⟨⟨0,0,1/200,39/50,0,0,41/200⟩,1/1250⟩,
  ⟨⟨0,0,0,0,0,0,1/200⟩,39/100⟩]
def prot (m : List Rat) := serving cpgProteinK m (lowLots.map (·.comp))
example : checkSlabBoxValid drySalt.toSlabBox = false ∧
    designated (bars7.take 6 ++ [drySalt]) risky = .invalid ∧
    evaluateFrozenCpgBatchSheet risky = .indeterminate ∧
    checkNominalCpgInSlab bars7 lowLots = true ∧ inside risky miss = true ∧
    prot miss = 800056/250025 ∧ prot miss < 16/5 := by decide +kernel

-- P7-02. The declared grid and enforcement bounds do not implement nearest-value rounding.
def nominal (k : CpgLinCoeff) := serving k cpgBatchSheet (nomsCpg.map (·.comp))
def mix := cpgBatchBlend bars7 cpgBatchSheet
example : evaluateFrozenCpgBatchSheet cpgBatchSheet = .verified ∧
    checkNominalCpgInSlab bars7 nomsCpg = true ∧ nominal cpgFiberK = 35379/5000 ∧
    nominal cpgSatFatK = 8202/15625 ∧ nominal cpgKcalK = 621319/5000 ∧
    40000 * gNaSum mix (nomsCpg.map (·.sodium)) = 11641/125 := by decide +kernel
def maxNaBound := 40000 * vsum 7 (fun j => gRowOf (fun s => s.sodium.hi) bars7 j *
    (Vec.ofList cpgBatchSheet j + 500 * Vec.ofList defaultCpgScale.taus j)) /
    vsum 7 (fun j => Vec.ofList cpgBatchSheet j - 500 * Vec.ofList defaultCpgScale.taus j)
example : maxNaBound = 1037608/9939 ∧ maxNaBound < 235/2 ∧ Lcpg.label.declSodiumMg = 120 := by
  decide +kernel
def b1 := cpgBlendOf (nominalCpgIngredients bars7 nomsCpg) (Vec.ofList caseB1Cert.primal)
example : evaluateCpg LcaseB1 b1 = .verified ∧ LcaseB1.label.declFiber = 0 ∧
    40 * gLinSum (fun s => cpgFiberK.gSlabLower s) b1 = 28/5 ∧
    evaluateFrozenCpgBenchmark b1 = .indeterminate := by decide +kernel

-- P7-03. Synthetic point lots isolate RACC from serving size. Roles are held fixed.
def smallPoint (s : CpgIngredient) :=
  nominalCpgIngredient s ⟨⟨7/100,2/100,12/100,38/100,21/100,0,15/100⟩,4/1000⟩
def small := cpgBatchBlend (bars7.map smallPoint) cpgBatchSheet
def thirty := { Lcpg with label := { Lcpg.label with servingG := 30 } }
example : evaluateCpg thirty small = .verified ∧
    30 * gLinSum (fun s => cpgTotalFatK.gSlabUpper s) small = 27/10 ∧
    50 * gLinSum (fun s => cpgTotalFatK.gSlabUpper s) small = 9/2 ∧
    50000 * gLinSum (fun s => s.sodium.hi) small = 200 ∧
    40000 * gLinSum (fun s => s.sodium.hi) small = 160 ∧
    evaluateFrozenCpgBenchmark small = .indeterminate ∧
    evaluateDesignatedCpgBatch thirty (bars7.map smallPoint) defaultCpgScale cpgBatchSheet =
      .invalid := by decide +kernel

-- P7-04. Regeneration can rewrite an identifier after string escaping.
def renamed (n : String) := { oats with name := n } :: bars7.tail
example : ("lot_@@nominal_float@@" : String) ≠ "lot_2.242913" ∧
    designated (renamed "lot_2.242913") cpgBatchSheet = .verified ∧
    renamed "lot_2.242913" ≠ bars7 := by decide +kernel

-- P7-05. Python vars() can alias frozen records. Lean's reference stays fixed.
def weak := { Lcpg with label := { Lcpg.label with declProtein := 3 } }
example : evaluateCpgBatch weak bars7 defaultCpgScale risky = .verified ∧
    evaluateDesignatedCpgBatch weak bars7 defaultCpgScale risky = .invalid := by decide +kernel

-- P7-06. Sensitivity to qualifying fiber, protein class and energy treatment.
example : nominal cpgFiberK - 40 * (393/10) / 500 * (86/100) = 109299/25000 ∧
    (109299/25000 : Rat) < Lcpg.minHighFiberG ∧
    nominal cpgFiberK - 40 * (173/10) / 500 * (86/100) = 147139/25000 ∧
    (147139/25000 : Rat) < Lcpg.label.declFiber ∧
    nominal cpgProteinK = 249817/62500 ∧ nominal cpgProteinK < Lcpg.label.declProtein := by
  decide +kernel

-- P7-07. The runtime trim predicate is narrower than CSV identity checks.
example : cpgTrimName "\x0b" ≠ [] ∧ cpgTrimName "\x0c" ≠ [] ∧ cpgTrimName "\xa0" ≠ [] ∧
    cpgTrimName " \t\r\n" = [] ∧ designated (renamed "\xa0") cpgBatchSheet = .verified ∧
    designated (renamed "\u200b") cpgBatchSheet = .verified := by decide +kernel
def aliasNames := { oats with name := "\xe9" } ::
    { bars7[1]'(by decide) with name := "e\u0301" } :: bars7.drop 2
example : designated aliasNames cpgBatchSheet = .verified ∧
    ("x\\y\"z" : String).toList.length = 5 := by decide +kernel

-- P7-08. Move almond butter alone below the minimizing vertex.
def under (d : Rat) : List Rat := [1449/5,89/5,199/5,142/5,101/10-d,223/2,53/20]
example : under 0 = batchWorstMass ∧ inside cpgBatchSheet (under 0) = true ∧
    prot (under 0) - 16/5 = 92/250025 ∧ prot (under (23/475)) = 16/5 ∧
    prot (under (48/1000)) > 16/5 ∧ prot (under (49/1000)) < 16/5 ∧
    inside cpgBatchSheet (under (49/1000)) = false := by decide +kernel

-- Controls for nominal binding, weight signs, mass closure and malformed certificates.
def badNom : CpgNom := ⟨⟨53/1000,3/250,1/5,1/2,1/25,3/50,23/200⟩,1/10000⟩
example : checkCpgIngredientValid (nominalCpgIngredient oats badNom) = true ∧
    checkNominalCpgInSlab bars7 (badNom :: nomsCpg.tail) = false ∧
    checkCpgSlabPoR Lcpg bars7 (badNom :: nomsCpg.tail) slabCert nominalCert = false ∧
    checkNominalCpgInSlab bars7 ({ badNom with comp := (nomsCpg[0]'(by decide)).comp,
                                               sodium := 1/10 } :: nomsCpg.tail) = false ∧
    checkDesignatedCpgPoR slabCert { nominalCert with epsilon := 1/100 } = false ∧
    checkDesignatedCpgPoR slabCert slabCert = false := by decide +kernel
example : checkCpgLineValid (salt,0) = true ∧ checkCpgLineValid (salt,-1/1000) = false ∧
    checkCpgIngredientValid { salt with sodium := ⟨0,salt.residual.lo⟩ } = true ∧
    checkCpgIngredientValid { salt with sodium := ⟨0,salt.residual.lo+1/10000⟩ } = false ∧
    evaluateCpgWithFarkas LcaseC bars7 slabCert.primal ⟨caseCRay.ray.tail⟩ =
      .indeterminate := by decide +kernel

-- P7-09. Frozen limits, frozen ingredients and an exact mass vector are different predicates.
def shift (d : Rat) : List Rat := [2903/10-d,173/10,393/10,289/10+d,53/5,111,26/10]
def other := { oats with costPerKg := 0 } :: bars7.tail
example : evaluateFrozenCpgBenchmark (cpgBatchBlend other (shift (1/100))) = .verified ∧
    designated other cpgBatchSheet = .verified ∧
    evaluateCpgBatch Lcpg bars7 defaultCpgScale (shift (1/100)) = .verified ∧
    evaluateFrozenCpgBatchSheet (shift (1/100)) = .invalid ∧
    shift (1/10) ≠ cpgBatchSheet ∧ evaluateFrozenCpgBatchSheet (shift (1/10)) = .verified := by
  decide +kernel
def tiny := { defaultCpgScale with batchMassKg := 50 }
def resized := cpgBatchSheet.map (· / 10)
example : evaluateCpgBatch Lcpg bars7 tiny resized = .verified ∧
    evaluateDesignatedCpgBatch Lcpg bars7 tiny resized = .invalid ∧
    evaluateCpgBatch Lcpg bars7 { tiny with taus := tiny.taus.map (· * 10) } resized =
      .indeterminate ∧
    evaluateDesignatedCpgBatch Lcpg bars7
      { defaultCpgScale with taus := List.replicate 7 0 } cpgBatchSheet = .invalid := by
  decide +kernel

-- Both extrema for every benchmark row functional, cross-checked by exact vertex enumeration.
def limits (k : CpgLinCoeff) := bars7.map (fun s => (k.gSlabLower s, k.gSlabUpper s))
example : limits cpgTotalFatK = [(1/20,2/25),(0,0),(0,0),(21/200,7/40),(469/1000,613/1000),(0,0),(0,0)] ∧
    limits cpgSatFatK = [(1/125,2/125),(0,0),(0,0),(7/100,11/100),(17/500,29/500),(0,0),(0,0)] ∧
    limits cpgProteinK = [(14/125,21/125),(0,0),(1/100,4/125),(17/100,23/100),(7/40,49/200),(1/200,1/50),(0,0)] ∧
    limits cpgFiberK = [(3/40,13/100),(81/100,91/100),(159/200,917/1000),(7/25,393/1000),(3/40,127/1000),(0,0),(0,0)] ∧
    limits cpgMoistureK = [(17/200,29/200),(1/40,13/200),(1/25,9/100),(3/100,3/50),(9/500,21/500),(31/200,51/200),(1/500,1/125)] ∧
    limits cpgKcalK = [(1577/500,94/25),(191/100,109/50),(3/25,103/250),(2629/1000,713/200),(5569/1000,6617/1000),(731/250,839/250),(0,0)] := by decide +kernel

end RobustFormulation.GateSeven
