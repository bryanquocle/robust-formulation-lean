import RobustFormulation.Phase4Witnesses
open RobustFormulation RobustFormulation.Witnesses RobustFormulation.Phase4Witnesses
set_option maxHeartbeats 16000000

-- Extra weights are lost before validation. Negative and non-unit total.
def extra := coupledRobustCert.primal ++ [-1]
example : evaluateCoupledWithFarkas L ings extra coupledCaseCRay = .verified := by decide +kernel
example : evaluateCoupledWithFarkas L widened extra coupledCaseCRay = .infeasible := by decide +kernel
example : checkCoupledRobustOptimal L ings {coupledRobustCert with primal := extra} = false := by decide +kernel

-- Omit the zero pork weight after moving pork to the end.
def reordered := ings.take 1 ++ ings.drop 2 ++ (ings.drop 1).take 1
example : evaluateCoupledWithFarkas L reordered [968/1000,0,0,17/1000,15/1000] coupledCaseCRay = .verified := by decide +kernel

-- No reliance on upper-bound attainment in Case C.
def proteinRay : FarkasCert := ⟨[0,2/25,0,0,0,0,4/5,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]⟩
def stressLP := buildCoupledRobustLP L widened
example : checkFarkasIneq 22 6 stressLP.A stressLP.b proteinRay = true := by decide +kernel
example : dot 22 (Vec.ofList proteinRay.ray) stressLP.b = 204/12500 := by decide +kernel
example : evaluateCoupledWithFarkas L widened coupledRobustCert.primal proteinRay = .infeasible := by decide +kernel

-- Rounded percentages with excess deducted from water.
def rounded : List Rat := [4020/10000,3300/10000,2199/10000,176/10000,155/10000,150/10000]
def roundedBlend := blendOf ings (Vec.ofList rounded)
example : evaluateCoupled L roundedBlend = .indeterminate := by decide +kernel
example : coupledUpperSum fatK roundedBlend = 264054/1000000 := by decide +kernel

-- One mass-closed lot saturates rows 8, 13 and 15 at their respective yields.
def lot : List Comp :=
 [⟨22/100,62/100,16/100,0⟩,⟨53/100,38/100,9/100,0⟩,⟨0,1,0,0⟩,
  ⟨15/1000,6/100,88/100,5/1000⟩,⟨0,0,0,995/1000⟩,⟨3/100,8/100,6/100,8/100⟩]
example : RealizesCoupled coupledBlend lot :=
  checkNominalCoupledInBox_realizes (ings := ings) (noms := lot) (by decide +kernel) _
example : realSum fatK coupledBlend lot = 264/1000 := by decide +kernel
example : realSum branch2K coupledBlend lot = 4848/10000 := by decide +kernel
example : realSum proteinK coupledBlend lot = 1104/10000 := by decide +kernel
example : realSum fatK roundedBlend lot = 264054/1000000 := by decide +kernel

-- Outside the prescribed coefficient family, tightness is lost.
def salty : IngredientBox := ⟨"salt", .salt, .none, ⟨0,0⟩, ⟨1/10,1/10⟩, ⟨0,0⟩, ⟨0,1⟩, 1⟩
example : checkCoupledLineValid (salty,1) = true := by decide +kernel
example : LinCoeff.coupledUpper ⟨0,0,0,2⟩ salty = 19/10 := by decide +kernel

-- Same default limits, prices, and COA boxes. Other in-range baselines.

def lowCert : PrimalDualCert := ⟨[(44819/162500), (677177/1625000), (847283/3250000), (11/625), (3541/250000), (3/200)], [(1/100), (0), (0), (0), (347379/65000), (0), (4012703/130000), (0), (1787/650), (0), (0), (0), (0), (0), (2577/65), (0), (29/100), (0), (0), (0), (0), (0)], (979009413/325000000), (979009413/325000000), 0⟩
example : checkCoupledPriceOfRobustness L ings noms (22/25) coupledRobustCert lowCert = true := by decide +kernel
def highCert : PrimalDualCert := ⟨[(46921/162500), (707743/1625000), (739197/3250000), (23/1250), (3719/250000), (3/200)], [(1/100), (0), (0), (0), (347379/65000), (0), (4012703/130000), (0), (1787/650), (0), (0), (0), (0), (0), (2577/65), (0), (29/100), (0), (0), (0), (0), (0)], (1022177867/325000000), (1022177867/325000000), 0⟩
example : checkCoupledPriceOfRobustness L ings noms (23/25) coupledRobustCert highCert = true := by decide +kernel
-- Non-CSV nominal water with the original two certificates.
def changedNom : List Comp := ⟨1/5,3/5,17/100,0⟩ :: noms.tail
example : checkCoupledPriceOfRobustness L ings changedNom yNom coupledRobustCert nominalCert = true := by decide +kernel
-- A 1% residual in both meats preserves the protein-floor example.
def residualLot : List Comp := [⟨22/100,61/100,16/100,0⟩,⟨53/100,37/100,9/100,0⟩] ++ lot.drop 2
example : RealizesCoupled coupledBlend residualLot :=
  checkNominalCoupledInBox_realizes (ings := ings) (noms := residualLot) (by decide +kernel) _
example : realSum proteinK coupledBlend residualLot = 1104/10000 := by decide +kernel
example : realSum fatK roundedBlend residualLot = 264054/1000000 := by decide +kernel
example : RealizesCoupled roundedBlend residualLot :=
  checkNominalCoupledInBox_realizes (ings := ings) (noms := residualLot) (by decide +kernel) _
