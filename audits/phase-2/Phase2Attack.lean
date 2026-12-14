import RobustFormulation.Checker
open RobustFormulation
set_option maxHeartbeats 4000000
def L := defaultFSISLimits
def pt (v : Rat) : Interval := ⟨v,v⟩
def beef : IngredientBox := ⟨"beef_80_20",.skeletalMeat,.group1,⟨18/100,22/100⟩,⟨60/100,64/100⟩,⟨16/100,18/100⟩,pt 0,62/10⟩
def pork : IngredientBox := ⟨"pork_50_50",.skeletalMeat,.group1,⟨47/100,53/100⟩,⟨36/100,42/100⟩,⟨9/100,11/100⟩,pt 0,26/10⟩
def spi : IngredientBox := ⟨"soy_protein_isolate",.binderSPI,.group2,⟨5/1000,15/1000⟩,⟨4/100,6/100⟩,⟨88/100,92/100⟩,⟨5/1000,15/1000⟩,48/10⟩
def salt : IngredientBox := ⟨"salt",.salt,.none,pt 0,pt 0,pt 0,⟨995/1000,1⟩,3/10⟩
def spice : IngredientBox := ⟨"seasoning_cure",.seasoning,.group2,⟨1/100,3/100⟩,⟨4/100,8/100⟩,⟨6/100,10/100⟩,⟨8/100,12/100⟩,85/10⟩
def water : IngredientBox := ⟨"water_ice",.waterIce,.none,pt 0,pt 1,pt 0,pt 0,1/100⟩
def swap (i : IngredientBox) : Blend := [(beef,53/100),(pork,12/100),(water,302/1000),(i,17/1000),(salt,16/1000),(spice,15/1000)]
def dup (i : IngredientBox) : Blend := [(beef,75/100),(water,189/1000),(spi,15/1000),(i,15/1000),(salt,16/1000),(spice,15/1000)]
def chicken : IngredientBox := ⟨"chicken",.skeletalMeat,.group1,pt (4/100),pt (74/100),pt (21/100),pt 0,1⟩
def bird : Blend := [(beef,65/100),(chicken,20/100),(water,118/1000),(salt,17/1000),(spice,15/1000)]
def base (f w p : Rat) : Blend := [({beef with fat := pt f, moisture := pt w, protein := pt p},968/1000),(salt,17/1000),(spice,15/1000)]
def dry := base (1/100) (5/100) (9/10)
def fatty := base (28/100) (49/100) (22/100)
def flat := base (20/100) (62/100) (17/100)
def checks := [
 checkRobust L (swap spi),checkRobust L (swap {spi with proteinGroup := .group1}),
 checkRobust {L with group2Allowance := 2/100} (swap spi),
 checkRobust L (dup spi),checkRobust L (dup {spi with role := .waterIce}),
 checkRobust L bird,checkRobust L dry, checkRobust L fatty,
 checkRobust {L with maxFat := 31/100} fatty,checkRobust {L with minProtein := -1} flat,
 checkPrimalDual 1 2 (Mat.ofLists [[1,1]]) (Vec.ofList [1]) (Vec.ofList [1,2]) ⟨[0,1],[1],2,1,1⟩,
 checkPrimalDual 0 0 (fun _ _ => 0) (fun _ => 0) (fun _ => 0) ⟨[],[],0,0,0⟩,
 checkFarkas 1 0 (fun _ _ => 0) (Vec.ofList [1]) ⟨[-1]⟩]
#eval checks
#eval upperSum branch2K (swap spi)
#eval upperSum branch2K (swap {spi with proteinGroup := .group1})
#eval upperSum branch1K (swap spi)
#eval upperSum fatK fatty
#eval evaluate L (swap spi)

def bad : IngredientBox := {beef with fat := pt (20/100), moisture := pt (655/1000), protein := pt (144/1000)}
def swap2 (i : IngredientBox) : Blend := [(bad,65/100),(water,302/1000),(i,175/10000),(salt,155/10000),({spice with protein := pt (1/10)},15/1000)]
def dup2 (i : IngredientBox) : Blend := [(beef,75/100),(water,203/1000),(spi,15/1000),(i,15/1000),(salt,17/1000)]
#eval [checkRobust L (swap2 spi),checkRobust L (swap2 {spi with proteinGroup := .group1}),checkRobust L (dup2 {spi with role := .seasoning})]
#eval upperSum branch2K (swap2 spi)
#eval upperSum fatK fatty

example : checks = [false,true,true,false,true,true,true,false,true,true,true,true,true] := by decide +kernel
example : checkRobust L (dup2 {spi with role := .seasoning}) = true := by decide +kernel
example : checkRobust L (swap2 spi) = false := by decide +kernel
example : checkRobust L (swap2 {spi with proteinGroup := .group1}) = true := by decide +kernel
example : evaluate L fatty = .indeterminate := by decide +kernel
example : evaluate L (base (3/10) (47/100) (22/100)) = .indeterminate := by decide +kernel
example : checkRobust L flat = true := by decide +kernel
example : checkPrimalDual 1 2 (Mat.ofLists [[1,1]]) (Vec.ofList [1]) (Vec.ofList [1,2]) ⟨[0,1],[1],2,1,0⟩ = false := by decide +kernel
-- One component exceeds the allowed fat concentration at every yield.
example : checkRobust L (base (3/10) (47/100) (22/100)) = false := by decide +kernel
-- Two different solver problems, one zero-dimensional, one with six columns.
example : checkPrimalDual 0 6 (Mat.ofLists []) (Vec.ofList [])
    (Vec.ofList [62/10,26/10,1/100,48/10,3/10,85/10])
    ⟨[0,0,0,0,0,0],[],0,0,0⟩ = true := by decide +kernel
-- Maximal water and fat, P2 > 1%, same realized COA in either encoding.
def lot : List Comp := [⟨20/100,655/1000,144/1000,0⟩,⟨0,1,0,0⟩,
  ⟨15/1000,6/100,88/100,5/1000⟩,⟨0,0,0,1⟩,⟨3/100,8/100,1/10,8/100⟩]
example : realSum branch2K (swap2 spi) lot = 7781/16000 := by decide +kernel
example : realSum branch2K (swap2 {spi with proteinGroup := .group1}) lot = 33977/80000 := by decide +kernel


