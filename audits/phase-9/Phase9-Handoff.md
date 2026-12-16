# Phase 9 AllergenGraph Gate 3 audit

Baseline 6ec640abd4134c10a31bb9bcfdb63b7033a6e67a on local main, freeze 40a4b7b. Recommend withholding scheduling and Python parity sign-off. No contradiction found in the Lean implications for their actual premises. A frozen verdict binds catalog membership but leaves open the order of material availability, prior line history and consistency of label statements.

## Verification

Clean checkout at entry. Lake completed 68 jobs without warnings. AxiomAudit returned 1,182 declarations with only propext, Classical.choice and Quot.sound where applicable. Zero imports in AllergenGraph. Anaconda ran 36 Phase 9 and 172 earlier tests, all passed with zero skips. All eight witness regenerations matched byte for byte (python/test_allergen_verify.py:264–268 and python/test_solve_and_emit.py:2286). Frozen prior modules and datasets unchanged since freeze. The audit module compiles with `lake env lean audits/phase-9/Phase9Attack.lean`.

Line references below use G = RobustFormulation/AllergenGraph.lean, W = RobustFormulation/Phase9Witnesses.lean, R = RobustFormulation/Phase9Regressions.lean, P = python/allergen_verify.py, T = python/test_allergen_verify.py, A = audits/phase-9/Phase9Attack.lean. Severity concerns reliance on the affected output. The examples use synthetic data and establish no actual consumer exposure.

## P9-01 | High | Frozen schedule consumes future material

G:365–376,557–574 · W:79–86 · P:372–382,439–449 · A:12–18.

Rank orders rework edges only. Positions order each line separately. On A, milk run 0 at slot 0 takes run 1 at slot 1 as its parent. Ranks 1 and 0 satisfy the graph. Even Tier 3 verifies. The four-run case has line edges 0→1 and 2→3 and cross-line parent edges 1→2 and 3→0. No global execution order exists. A same-line parent-position check alone misses this cycle.

**Acceptance.** Require a common topological order for the union of line-successor and parent edges. Reject both examples as invalid in all tiers. Preserve feasible cross-line rework and allow unrelated lines to interleave. If physical readiness matters, bind completion and release times separately.

## P9-02 | High | Python silently loses rework ancestry

P:182–194,218–229,318–323,342–382,439–456,528–548 · T:113–133 · A:20–26.

A frozen SKU5 on A feeds SKU2 on B. A tuple parent (0,) produces indeterminate. Raw Run with parents=iter([0]) verifies at every tier. Graph validation consumes the iterator before closure. Separately, effective_direct(iter(b4), last) misses sesame because recursive lookup cannot rewind the context. A top-level schedule iterator through the evaluator works. The typed Lean tuple-equivalent case rejects the unsafe candidate.

**Acceptance.** Enforce immutable tuple fields at construction or reject malformed nested fields at every public boundary. Materialize the lookup context once before recursion. Test repeated evaluations, two-hop ancestry and cross-line transfers. A one-shot parent must either be rejected or preserve the original verdict.

## P9-03 | High | Multi-line feasibility contradicts the wash verdict

SPEC.md:343–345 · G:716–718,894–898,940–970 · P:472–485 · A:28–37.

SKU2 on A and SKU3 on B pass frozen checks at zero washes. The same budget evaluator returns verified with empty K and infeasible with K2. The negative branch ignores line partitioning. Its theorem excludes only single sequences accepted by checkLineFrom and covering K. The positive branch accepts separate lines.

**Acceptance.** Bind both branches to a single-line domain or prove and implement a line-aware bound. Two independent lines here must never yield infeasible. Keep K2 and K3 on A unchanged. Coverage must continue to use effective sets. In A the SKU3 child inherits almond from SKU2, making the sets comparable and removing K2 coverage. This is expected. The raw-direct version in audits/phase-9/Phase9-Spec-and-Handoff.md:93–94 is too strong.

## P9-04 | High | Frozen labels can contradict free-from statements

G:275–277,508–522,606–618 · W:27–36,79–86 · P:409–414 · A:39–43.

SKU0 claims peanut-free but passes with either peanut advisory labeling or a positive peanut declaration. SKU1 declares milk and passes with a milk advisory too. PAL is ignored and the direct-to-label check permits arbitrary extras. [FDA Edition 5 D.13–D.15](https://www.fda.gov/media/117410/download#page=22) advises against the conflicting statements. [21 USC 343(a) and (w)](https://www.govinfo.gov/content/pkg/USCODE-2024-title21/html/USCODE-2024-title21-chap9-subchapIV-sec343.htm) distinguish misleading labeling from source disclosure.

**Acceptance.** Keep PAL powerless to excuse residue. Add a separate consistency check for claims against declarations and advisories, plus intentional sources against advisories. Route unexplained positive declarations to review. Preserve physical hazard checks independently of label text.

## P9-05 | High deployment limitation | Schedule boundaries reset exposure

G:535–540,572–574,637–660 · W:80–86,313–334 · R:148–155 · A:45–58.

Walnut then almond fails together but both fragments verify separately. Every public schedule starts from an empty line. checkLineFrom correctly rejects the almond run given walnut residue and rejects unknown exposure. Two unmarked milk runs on B pass StrictDedicatedSafe although the second fails the per-run strict test. Marking the second dedicated makes the strict schedule fail while Tier 3 still verifies. Line_B itself has no exclusive-use policy. This matches the conditional definition in the implementation handoff line 87.

**Acceptance.** Require a documented clean origin or carry prior line state across planning windows. Bind dedicated policy to equipment identity if required and enforce it in the corresponding verdict. Test concatenated versus continued schedules and prohibit loss of history at shift boundaries.

## P9-06 | Medium model limitation | Supplier and equipment histories take different paths

G:225–232,305–325,469–475,512–533 · R:137–141 · A:60–70,109–113 · P:400–419.

A milk product with possible supplier sesame contact and no claims precedes sesame-free SKU1 on A. Tier 2 verifies. Using that same product as a rework parent on B instead blocks the claim. Supplier CC follows ancestry but never enters line state. In the separate history example, a prior walnut exposure moved below LOD on A does not accompany a washed-line product reworked on B. B's tree-nut-free child verifies. Without cleaning the parent fails and the full schedule remains indeterminate, even though the child alone passes its local predicate.

**Acceptance.** Document the disposition of possible exposure in the hazard analysis. If unresolved exposure follows material or equipment, propagate a distinct possible-exposure flag or hold for review. Avoid automatically turning a supplier advisory into a confirmed ingredient. Test both histories and retain rejection of the failed parent. [21 CFR 117.135(c)(2) and (3)](https://www.ecfr.gov/current/title-21/section-117.135) addresses cross-contact, labeling and sanitation without prescribing this graph policy.

## P9-07 | High regulatory interpretation | B2 does not prove misbranding

SPEC.md:352,359 · W:165–179,327–345 · G:500–514 · A:72–79.

Every B2 nine-bit run declares its modeled direct sources. Walnut remains on equipment before the almond run. The species-aware rejection demonstrates an uncontrolled modeled transition. [FDA Edition 5 D.11](https://www.fda.gov/media/117410/download#page=21) distinguishes inadvertent carryover from the ingredient declaration duty under [343(w)](https://www.govinfo.gov/content/pkg/USCODE-2024-title21/html/USCODE-2024-title21-chap9-subchapIV-sec343.htm). Neither actual transfer nor a statutory violation follows from this result.

**Acceptance.** Correct the legal characterization and explicitly preserve the equipment-versus-ingredient comparison. Reconcile B7 in the next approved spec edit. SKU0 claims tree-nut-free, so under rule (iii) walnut history blocks it even after a passing swab. The logged milk control is appropriate. A below-LOD observation is not proof of absence or a universal FDA prohibition on claims.

## P9-08 | High | Malformed Python cleaning records change semantics

P:113–161,170–229,326–327,400–406,528–534,798–817 · A:81–85.

make_run accepts a wet-wash tuple whose cleared field is a string. Python membership then uses substring matching and the frozen walnut-to-almond transition passes. A one-element wet-wash tuple raises IndexError. The string “false” fails the mirror's identity check but lean_cleaning serializes it as true by truthiness. This affects direct helpers, not the canonical benchmark builder. Raw Boolean and negative IDs, positions and ranks can verify. False resolves to parent 0. Tier 2 accepts an NBSP-only name where CSV rejects it. ASCII padding fails as intended.

**Acceptance.** Validate complete action shape, exact Boolean swab and canonical source tuples, plus every nested SKU and natural-number field. Share validation with serialization. Reject malformed records before evaluating or emitting. Define whether direct Tier 2 names must match CSV hygiene.

## P9-09 | Medium regression gap | B4 masks the cause of rejection

SPEC.md:356 · W:224–245 · R:87–92 · P:671–676,719–721 · A:87–93.

The first two runs already fail the SKU4 sesame-free claim. The final SKU2 omits peanut and soybean as well as sesame and conflicts with its claims. A proves an isolated pair using claim-free recipients. With all other sources declared the missing sesame alone fails, and adding it verifies.

**Acceptance.** Retain B4's reachability proof and add this one-field differential regression. Require a verified prefix and a final label difference of exactly sesame. Identify intentional rework separately from unintended carryover.

## P9-10 | High input binding | Major source hidden in non-major metadata

G:48–61,109–122,190–197 · P:38–44,70–94,267–283 · W:302–309 · A:95–100.

Replacing the first rolled_oats token with peanut in the non-major column passes CSV parsing and Tier 2 with an empty direct set and a peanut-free claim. Tier 3 rejects the altered SKU. This is a classification gap even with valid CSV syntax. [21 CFR 101.4(a)](https://www.ecfr.gov/current/title-21/section-101.4) concerns actual ingredient declarations. B6 checks a string, not a complete label.

The twelve tree-nut entries match [FDA Edition 5 Table 1 and C.8](https://www.fda.gov/media/117410/download#page=15), including California walnut versus English/Persian walnut. Some entries cover genera. Coconut's exclusion is consistent. Five fish and four shellfish tokens cover a finite subset. The parser rejects bass, an FDA example, rather than mapping it silently. [FDA Edition 5 C.5–C.6](https://www.fda.gov/media/117410/download#page=14) discusses seafood names.

**Acceptance.** Flag recognized sources in non-major data, require reviewed ingredient-to-source mappings for ambiguous terms and exemptions, and retain unknown-source rejection. Version species lists and retest category expansion on extension.

## P9-11 | Low | Empty work and wash accounting

G:208–210,567–574,687–689 · W:79–86 · A:102–107 · P:459–460.

An empty frozen schedule verifies vacuously. Repeated SKUs with distinct run IDs are allowed. A passing empty-clearance action at slot zero costs one wash even with no preceding run and returns indeterminate at zero budget. These are coherent action counts but insufficient evidence of order fulfillment.

**Acceptance.** Document whether the budget counts initial sanitation or only transitions. Bind required run multiplicities before interpreting verification as completion. Preserve duplicate-ID rejection.

## P9-12 | Medium interface gap | Custom emitter branch is unreachable for changed SKUs

P:643–659,699–703,735–743,1073–1096,1125–1129 · T:270–296 · A:115–117.

A benign SKU1 rename parses, then fails Tier 3 b1 before output. The union of the six frozen preflight checks includes every required SKU. As a result no changed SKU reaches the custom provenance banner. Equivalent records with different text can still emit. verify_benchmarks(iter(S)) raises KeyError through repeated consumption. The test for a custom banner calls the helper directly.

**Acceptance.** Explicitly restrict the emitter to the frozen contract with an early diagnostic, or separate custom catalog verification from canonical checks. Materialize once at the benchmark boundary. Test a rename end to end and preserve no-write behavior on failure.

## Independent scheduling checks

G:301–317,365–376,469–475,894–898,940–945 · P:555–636.

No fuel counterexample on valid graphs. Strictly descending natural ranks bound ancestry depth. Missing parents and duplicate IDs are rejected before schedule evaluation. Repeated edges can duplicate list entries without changing set membership. A nonempty initial state can only add constraints.

The replay computes minimum chain count by enumerating partitions, then searches remaining jobs, residue, history and every relevant partial or full clearance. It agrees with matching, antichain size and optimal wash count on the empty catalog, the first five, six and seven entries, and 100 seeded catalogs. The six and seven cases require one and two washes. The first five differ from B1, which skips SKU3. Greedy on milk then SKU0 needs one wash while reversing the order needs zero. For fixed order with no rework, every passing transition leaves exactly the next direct set as residue. Extra clearance cannot remove exposure history. The search checks the modeled unit wash cost only.

## Python replay

Run from the repository root in PowerShell. Assertions reproduce baseline defects and controls. The custom file is in memory. The printed KeyError is expected.

```powershell
@'
import sys,itertools as it,random,io
from pathlib import Path
from dataclasses import replace as R
from unittest.mock import patch
sys.path.insert(0,"python")
import allergen_verify as v
S=v.FROZEN_ALLERGEN_SKUS
A,B="Line_A","Line_B"
def run(i,j,line=A,**kw):
 return v.make_run(i,line,i,S[j],**kw)
F=v.evaluate_frozen_allergen_schedule
T=v.evaluate_designated_plant_schedule
E=v.evaluate_schedule
V,I,X="verified","indeterminate","invalid"
assert F([run(0,1,parents=(1,),rank=1),run(1,1)])==V
assert F([run(0,1,parents=(3,),rank=1),run(1,1),run(2,1,B,parents=(1,),rank=1),run(3,1,B)])==V
parent=run(0,5)
child=run(1,2,B,rank=1,parents=(0,))
for evaluate in E,T,F:
 assert evaluate([parent,child])==I
 assert evaluate([parent,R(child,parents=iter([0]))])==V
 assert evaluate(iter([parent,child]))==I
assert v.effective_direct(iter([parent,child]),child)==v.effective_direct([parent,child],child)
for kw in (dict(run_id=True),dict(position=False),dict(rank=True),
           dict(run_id=-1),dict(position=-1),dict(rank=-1)):
 assert F([R(run(0,1),**kw)])==V
assert F([run(0,1),R(run(1,1,rank=1),parents=(False,))])==V
ab=[run(0,2),run(1,3,B)]
K=(S[2].direct,S[3].direct)
assert F(ab)==V and v.changeover_wash_count(ab)==0
assert v.evaluate_schedule_with_antichain(0,ab,K)=="infeasible"
assert v.evaluate_schedule_with_antichain(0,ab,[])==V
assert F([run(0,0,pal=("peanut",))])==F([run(0,1,pal=("milk",))])==V
assert F([run(0,0,label=("peanut",))])==V
assert F([run(0,3),run(1,2)])==I and F([run(1,2)])==V
assert v.check_strict_dedicated_safe([run(0,1,B),run(1,1,B)])
assert not v.check_strict_dedicated_safe([run(0,1,B),run(1,1,B,cleaning=v.DEDICATED)])
cc=v.make_sku("cc","possible",("milk",),supplier_cc=("sesame",))
z=v.make_run(0,A,0,cc)
assert T([z,run(1,1)])==V and T([z,run(1,1,B,parents=(0,),rank=1)])==I
bm=v.benchmarks(S)
assert E(bm["b7walnut"])==I and E(bm["b7milk"])==V
assert E(bm["b4"][:2])==I
assert set(v.effective_direct(bm["b4"],bm["b4"][2]))-set(bm["b4"][2].label)=={"peanut","soybean","sesame"}
r=run(1,2,cleaning=("wet_wash","tree_nut:walnut",True))
assert F([run(0,3),r])==V
bad=("wet_wash",(v.W,),"false")
assert not v.is_effective_wash(bad) and v.lean_cleaning(bad).endswith("true)")
try:F([run(0,1,cleaning=("wet_wash",))])
except IndexError:pass
else:raise AssertionError
assert T([R(run(0,1),sku=R(S[1],name=chr(160)))])==V
assert T([R(run(0,1),sku=R(S[1],name=" padded"))])==X
raw=v.CANON_CSV.read_text(encoding="utf-8")
def rename(n):return raw.replace("milk_whey_bar",n,1)
for name in (chr(160)," padded"):
 try:v.parse_allergen_csv_text(rename(name))
 except ValueError:pass
 else:raise AssertionError
q=v.parse_allergen_csv_text(raw.replace("rolled_oats","peanut",1))
assert T([v.make_run(0,A,0,q[0])])==V
for name in ("fish:bass","crustacean_shellfish:prawn","tree_nut:coconut"):
 try:v.parse_allergen(name,allow_category=False)
 except ValueError:pass
 else:raise AssertionError
assert F([])==V and v.changeover_wash_count([run(0,0,cleaning=v.wet_wash([],True))])==1
custom=Path("renamed.csv")
orig=Path.open
def mem(path,*args,**kw):
 if path==custom:return io.StringIO(rename("changed_name"))
 return orig(path,*args,**kw)
with patch.object(Path,"open",mem):
 try:v.render_witnesses(custom)
 except AssertionError as err:
  assert "Tier 3 b1" in str(err)
 else:raise AssertionError
try:v.verify_benchmarks(iter(S))
except (KeyError,TypeError) as err:print(type(err).__name__)
else:raise AssertionError
print("mirror cases passed")
# Closure needs stable lookup context even with correct tuple records.
three=bm["b4"]
assert "sesame" in v.effective_direct(three,three[-1])
assert "sesame" not in v.effective_direct(iter(three),three[-1])
assert not v.check_rework_graph_valid([parent,R(child,parents=(99,))])
assert v.check_rework_graph_valid([parent,R(child,parents=(0,0))])
assert len(v.effective_direct([parent,child],R(child,parents=(0,0))))==12
# Benchmarks together bind all seven slots.
keys=("b1","b2opt","b3opt","b6","b7dedicated","b7milk")
assert {r.sku for key in keys for r in bm[key]}==set(S)
assert v.WITNESS_PATH.read_bytes()==v.render_witnesses().encode()
from functools import lru_cache
def subsets(xs):
 for n in range(len(xs)+1):
  for c in it.combinations(xs,n):yield frozenset(c)
def oracle(cat):
 ids=frozenset(range(len(cat)))
 D=[frozenset(z.direct) for z in cat]
 def chain(J):
  return all(D[i]<=D[j] or D[j]<=D[i] for i,j in it.combinations(J,2))
 @lru_cache(None)
 def width(J):
  if not J:return 0
  return min(1+width(J-H) for H in subsets(J) if min(J) in H and chain(H))
 @lru_cache(None)
 def cost(J,res,hist):
  if not J:return 0
  best=999
  for i in J:
   z=cat[i]
   if z.unknown or set(z.free_from)&(res|hist|D[i]|set(z.supplier_cc)):continue
   for wipe in subsets(res):
    if res-wipe<=D[i]:
     best=min(best,int(bool(wipe))+cost(J-{i},D[i],hist|wipe))
  return best
 k=width(ids)
 cover=v.min_chain_cover(cat)
 assert len(v.max_antichain(cat))==len(cover)==k
 assert sorted(z.sku_id for c in cover for z in c)==sorted(z.sku_id for z in cat)
 assert all(set(a.direct)<=set(b.direct) for c in cover for a,b in zip(c,c[1:]))
 plan=v.optimal_single_line_schedule(cat)
 expected=cost(ids,frozenset(),frozenset())
 assert (999 if plan is None else v.changeover_wash_count(plan))==expected
 return k,expected
for n in [0,5,6,7]:print(n,oracle(S[:n]))
rng=random.Random(904)
pool=("milk","egg","peanut","sesame")
for t in range(100):
 cat=[]
 for i in range(1+t%5):
  direct=tuple(a for a in pool if rng.randrange(2))
  ff=tuple(a for a in pool if t%2 and a not in direct and not rng.randrange(4))
  cat.append(v.make_sku(str(i),str(i),direct,free_from=ff))
 oracle(cat)
assert v.changeover_wash_count(v.greedy_wash_schedule(S[1::-1]))==1
assert oracle(S[:2])==(1,0)
print("100 additional catalogs passed")
'@ | & 'C:\Users\bryan\anaconda3\python.exe' -B -
```
