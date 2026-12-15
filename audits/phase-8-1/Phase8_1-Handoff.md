# Phase 8.1 Track E | Gate 3 independent audit

Local main at aeec95418e056972c403974da6f3a2c68ed60084, freeze 7099575. Recommend holding custom emission and generic Python parity sign-off for P81-01 through P81-03. No false Lean verified or infeasible verdict found on valid inputs. The nine frozen Track E targets stand.

## Evidence and scope

Clean checkout before testing. Lake completed 62 jobs without warnings. AxiomAudit returned 1,048 declarations, only propext, Classical.choice and Quot.sound where applicable. Anaconda 3.9.7 / SciPy 1.7.1 passed 160 tests with zero skips including python/test_solve_and_emit.py:2247–2269,2284–2299. Seven byte-identical regenerations and the unchanged frozen modules/data relative to 7099575 preserve the 49 earlier targets. The new audit imports only the baseline witness module. Run `lake env lean audits/phase-8-1/Phase8_1Attack.lean` from the repository root. All Python examples below run in memory.

References use B = RobustFormulation/BioOperational.lean, W = RobustFormulation/Phase8_1Witnesses.lean, R = RobustFormulation/Phase8_1Regressions.lean, A = audits/phase-8-1/Phase8_1Attack.lean and P = python/solve_and_emit.py. Severity refers to the affected interface, not observed field harm.

## P81-01 | High | Successful emission can produce an unprovable theorem

P:5370,5376–5386,5429–5438,5570–5573,5619–5622 · B:756–761,885–899 · W:127–137 · A:7–17.

Change only microbial_protein cost from 4.80 to 0 in data/biosecurity_ration_stocks.csv:8, representing donated stock. The pipeline returns normally with res5_deployable false and writes an unconditional proof of true. The ±5% scale optimum costs 90011591/273600000. Its lentil coordinate is zero with τ = 1/1000. Lean accepts optimality, rejects deployability and calls its converted depot sheet invalid. The separate designated rounded sheet passes, so its guard does not catch this. Neither the bridge nor the kernel accepted the false theorem.

**Acceptance.** Check both deployability flags before opening output. Fail with scenario and bin or emit an explicitly different, compilable nondeployable case. Exercise this CSV in memory, preserve any existing output on rejection and retain frozen bytes. In python/test_solve_and_emit.py:2256 compare with RESILIENT_DEPOT, since DEFAULT_BIO_DEPOT misses the reserve tolerance.

## P81-02 | High | Generic Python depot false positive from mixed arithmetic

P:4110–4116,5189–5199,5307–5310,5318–5323 · B:153–168,783–809 · A:19–26.

Use the same numerical limit 2100 first as Fraction and then as 2100.0. Set margin_kcal to 25.247755 + 10⁻¹⁶ exactly. Python adds the rational margin to a float before dividing, losing the excess. Tier 1 returns True with zero slack versus False with exact slack −1/9500000000000000 and Lean .indeterminate. This deliberately tiny difference falsifies exact parity for untyped calls. It does not change the frozen Fraction pipeline.

**Acceptance.** Normalize or reject every non-rational limit before arithmetic, including direct row and LP calls. Require all coefficients, RHS and slacks to remain exact. Test the equality and both adjacent rational cases.

## P81-03 | Medium | Python preflight and diagnostic contracts

P:4153–4159,4285–4294,5151–5174,5273–5291 · B:525–531,683–685,885–890 · A:28–34.

With X = sheet/1000, scale preflight returns True for empty, short or long caps and even seven None stocks with correct caps. It calls bio_op_valid without checking bio_stocks_valid. The underlying helper only checks scale side conditions. Separately, setting X[4] to −10⁻⁶ yields no failed rows but evaluate_bio_op gives invalid. Signs are outside the row matrix. Infinity in fib_max raises OverflowError despite the promised Boolean contract. False in the frozen sugar slot converts to rational zero. No optimality or frozen-stock bypass follows from the side-condition helper alone.

**Acceptance.** Check stock validity and lengths before returning True, keep the distinction from optimality explicit, reject negative amounts before diagnostics, handle non-finite scalars consistently and define a Boolean policy. Require the replay's malformed cases to fail closed.

## P81-04 | Low | Identity and provenance boundaries

P:3953–3954,3979–3995,4119–4121,5326–5347,5418–5429 · B:990–1003 · W:235–245 · A:36–40.

Both designated APIs accept U+00A0 as the entire wheat name. CSV validation rejects this separator. ASCII trimming is intentional. Canonical roles and distinct trimmed names do not establish lot identity. Frozen Python compares the stock tuple, while emitted Lean closes over its own stocks7. Custom modules retain the same frozen function name. Notes-only edits produce equal tuples, so the provenance label denotes data equality, not source-file identity. The single-pass substitution preserved a literal @@fib@@ in a name. Permutations and off-grid controls failed as intended at the designated/frozen boundary.

**Acceptance.** Document the trusted identifier boundary and module-relative meaning of frozen. Require CSV-equivalent hygiene before promoting direct records. Distinguish actual source from benchmark equality if provenance is reported. Keep Tier 3 open to any passing grid sheet per W:236–237.

## P81-05 | High operational sensitivity | Guardband headroom and segregation

SPEC.md:301–308,319 · B:191–210,783–802 · W:192–227 · A:42–59.

Exact one-axis boundaries holding all other declared uncertainties in force, inclusive at equality. For a row a·x ≥ b with slack s, scaling every τ by t costs (t−1)Σ|aⱼ|τⱼ. The limiting t is the smallest row bound before a mass-box validity limit. All nonzero targets remain above tτ here. For α use the actual floor or ceiling divided by its worst batch mean.

| Profile | Admissible α interval | Maximum symmetric δ | Maximum common τ multiplier |
|---|---|---|---|
| Guarded | [21250000/22371029, 14250/13571] | 679/13571 ≈ 5.00332% (DON) | 609883/607602 ≈ 1.003754 (protein) |
| Unbuffered | [21000000/22371029, 15000/13571] | 1371029/22371029 ≈ 6.12859% (energy) | 7288245/2238694 ≈ 3.255579 (energy) |

The guarded row 3 slack is 2281/500000 kcal/person-day in cleared units. At the adverse corner, extra oil of 2281/471555 kg per batch (about 4.84 g) uses it up. Row 8 has 3/1750 µg slack before portion scaling. Corn and lentil guarded headroom is 0.1 kg each. These are separate limits, not a jointly expandable box. Exceeding a buffer does not imply a safety violation.

The lower-weight corner at α = 0.95 gives 576.0553 µg vitamin A at low assays. Exchange 0.2 g premix for equal flour in that portion with a compensating exchange elsewhere. Same total mass, 544.0553 µg after the 32 µg reduction. This constructed demixing case lies outside B:19–24 and W:7–11. It is not a measured frequency.

**Acceptance.** Report both profiles and units, retain the explicit homogeneity premise, and require independent portion-composition evidence before making recipient-level field claims.

## P81-06 | Medium | Fiber factor and planning claims

B:15–24,294–324,512–517 · W:3–11,43,208–215 · R:122–126 · P:5443–5454,5644–5647 · A:61–64.

At fibMax 2001 the guarded sheet still passes. At 2002 kcal/kg fiber its worst row 3 is −2604187/10⁹. This is an out-of-domain sensitivity, not evidence about these samples. [FAO FNP 77 chapter 3](https://www.fao.org/4/y5022e/y5022e04.htm) derives the general 2 kcal/g factor using assumed fermentability of 70%. It is not an empirical maximum for every fiber. [Chapter 2](https://www.fao.org/4/Y5022E/y5022e03.htm) distinguishes available carbohydrate from total by difference. The synthetic CSV separates fiber correctly. Supplying total carbohydrate as available would overcount 4 kcal per gram of included fiber before any fiber credit. Closure alone cannot verify assay definitions.

[Sphere 2018 Appendix 6, PDF page 260](https://spherestandards.org/wp-content/uploads/Sphere-Handbook-2018-EN.pdf#page=260) gives population planning minima including 550 µg vitamin A. It does not establish statutory individual thresholds, the project exposure model or adequacy for special groups. The word “statutory” overstates the supplied source.

**Acceptance.** Use “unbuffered project profile” in source and generator, record carbohydrate assay basis, and justify the factor interval for intended lots. Keep exclusions and shares separate from comprehensive nutrition or regulatory certification.

## P81-07 | Low | Raw propositions need their premises

B:191–220,468–481,525–545 · RobustFormulation/BiosecurityRation.lean:209–215,398–412 · A:66–98.

BioPortionCompliant accepts a 100%-fat, 100%-protein realization on half a kilogram of wheat with the custom floors in A. RealizesBio rejects it. Also a negative fibMax makes BioOpSlabCompliant vacuously true even on an empty ration. The validity checker rejects that spec. These follow the frozen definitions and do not defeat verified verdicts.

**Acceptance.** Document the membership and valid-domain premises on standalone uses. Export conclusions together with these premises when assessing a specific lot.

## P81-08 | Informational | Smaller certificates and exact cliffs

B:618–628,647–653 · W:84–104,151–169 · A:100–108.

Both published eight-row rays check. One common minimum-support alternative uses rows [2,3,8,12,13,17] with multipliers [17465,173600,221474,14098310,129153660,394770425]. Its transpose products are nonpositive and RHS products are 3048445/34 and 151898/3. The replay recursively drops each supported row, stopping only at exact feasible witnesses. Any smaller support must omit a supported row. Both searches visited 70 distinct subsets. This counts LP rows with nonnegativity implicit.

The exact breakpoints are the positive roots of aδ²+bδ+c = 0.

| Scenario | a | b | c | δ |
|---|---:|---:|---:|---:|
| Baseline | 115651034992678 | 237812620326180 | −4280818563658 | 1.7845925736% |
| Rescue | 136387605039/2 | 119153113000 | −24821978639/2 | 9.8596342080% |

Each original ray annihilates A. Multiplying its RHS product by 1−δ² gives the polynomial, positive above the root. At equality solve seven tight rows for (1−δ²)x and check every residual modulo the polynomial. The sign test compares the positive root to a rational crossing using exact arithmetic. Thus the real LP is feasible at equality. Rational δ below it admits rational solutions by monotonicity and rational polyhedral feasibility. The roots describe the LP boundary, not new Lean Rat constants. At extreme δ the validity guard can reject contradictory tightened vitamin bounds before a Farkas verdict.

**Acceptance.** Retain published witnesses. Optionally add the six-row cross-check and describe 2% and 10% as tested infeasible points rather than exact transition values.

## Independent controls and replay

All 208 distinct stock vertices (45,43,48,5,5,6,56) were enumerated by box corners and slab-face intersections with four coordinates fixed. Exact upper/lower comparisons covered 273 stock-functional cases, including extreme fiber factors. Seed 8101 samples 1,000 joint scenarios, not an exhaustive Cartesian product. The energy increment is Δe times nonnegative weighted fiber. Share slack changes by its negative times the nonnegative tightened share. No monotonicity reversal appeared. Mass, moisture and caps stay at batch level. Zero-cap and buffer-equality cases worked. Individual share limits can sum above one, a feasibility issue for positive energy. The sugar bin remains closed. Slotted records resist ordinary attribute writes but are not a security boundary against Python reflection.

Run from the repository root in PowerShell with the specified Anaconda environment. Assertions reproduce baseline behavior, including defects. No files are emitted.

```powershell
$env:Path = "C:\Users\bryan\anaconda3;C:\Users\bryan\anaconda3\Library\bin;C:\Users\bryan\anaconda3\Library\mingw-w64\bin;$env:Path"
@'
import sys, itertools as it, math
sys.path.insert(0,"python")
import solve_and_emit as s
from fractions import Fraction as Q
from dataclasses import replace as R
from decimal import Decimal
S,L,C,O,D,M=s.FROZEN_BIO_STOCKS,s.SPHERE_2018_BIO_LIMITS,s.RESILIENT_CAPS,s.DEFAULT_BIO_OP_SPEC,s.RESILIENT_DEPOT,s.OP_GUARD_DEPOT_SHEET
X=tuple(m/1000 for m in M)
U=lambda d:s.unbuffered_op_spec(2000,d)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
o=R(O,margins=R(O.margins,margin_kcal=Q("25.247755")+Q(1,10**16)))
check=s.check_bio_op_depot_batch
assert check(R(L,min_kcal=2100.0),C,o,S,D,M) and not check(L,C,o,S,D,M)
for cf in ((),C[:-1],C+(1,)):
 assert s.check_bio_op_scale_deployable(L,cf,O,S,D,X)
assert s.check_bio_op_scale_deployable(L,C,O,[None]*7,D,X)
x=(*X[:4],-Q(1,10**6),*X[5:])
assert not s.bio_op_failed_rows(L,C,O,S,x) and s.evaluate_bio_op(L,C,O,S,x)=="invalid"
for f in (float("inf"),Decimal("Infinity")):
 try:s.bio_op_spec_valid(R(O,fib_max=f))
 except OverflowError:pass
 else:raise AssertionError
assert s.check_frozen_op_depot_sheet(iter(S),iter((*M[:4],False,*M[5:])))
assert s.check_designated_op_depot_batch(L,C,O,(R(S[0],name=chr(160)),*S[1:]),D,M)
assert not s.check_frozen_op_depot_sheet(S[::-1],M)
assert check(L,iter(C),O,iter(S),D,iter(M))
for bad in ("x",b"x"):
 try:s.bio_op_rows(L,bad,O,S)
 except ValueError:pass
 else:raise AssertionError
for f in (s.build_bio_op_lp,s.build_bio_op_scale_lp):
 more=(D,) if f==s.build_bio_op_scale_lp else ()
 assert f(L,C,O,S,*more).A==f(L,iter(C),O,iter(S),*more).A
assert s.bio_op_valid(L,C,R(O,fib_max=Decimal("2000")))
for m in (O,O.margins):
 assert not hasattr(m,"__dict__")
copy=R(O)
object.__setattr__(copy,"fib_max",0)
assert copy!=O
assert not check(L,C,R(O,fib_max=2002),S,D,M)
assert s.bio_op_rows(L,C,O,S)[3][0][3]==-Q("943.11")
assert s.evaluate_bio_op(L,C,O,S,X)=="verified"
assert s.evaluate_bio_op(L,C,O,S[::-1],X)!="verified"
assert not s.check_designated_op_depot_batch(L,C,O,[S[0]]*7,D,M)
assert not s.check_designated_op_depot_batch(L,C,O,S,D,(M[0]+Q(1,100),*M[1:]))
assert s.bio_op_valid(L,C,R(O,margins=R(O.margins,margin_don_ug=60)))
assert not s.bio_op_valid(L,C,R(O,margins=R(O.margins,margin_don_ug=61)))
assert s.bio_op_valid(L,C,R(O,margins=R(O.margins,margin_vit_a_ug=Q(3000*19,21)-550)))
assert not s.bio_op_valid(L,C,R(O,margins=R(O.margins,margin_vit_a_ug=Q(3000*19,21)-549)))
assert not s.bio_op_valid(L,C,R(O,margins=R(O.margins,margin_fat_share=Q(84,100))))
from pathlib import Path
from io import StringIO
raw=Path("data/biosecurity_ration_stocks.csv").read_text()
class Source:
 def exists(self):return True
 name="custom.csv"
 def open(self,*a,**kw):return StringIO(raw.replace(",4.80,",",0,"))
class Sink:
 def open(self,*a,**kw):return self
 def __enter__(self):return self
 def __exit__(self,*a):pass
 def write(self,t):self.text=t
out=Sink()
res=s.run_pipeline_phase8_1(Source(),out)
assert not res["res5_deployable"] and res["res5_scale_x"][2]==0
print(next(x for x in out.text.splitlines() if x.startswith("def res5ScaleCert")))
assert "CUSTOM CSV" in out.text and "theorem res5_scale_deployable" in out.text
class Renamed(Source):
 def open(self,*a,**kw):return StringIO(raw.replace("wheat_flour","lot_@@fib@@"))
alt=Sink()
s.run_pipeline_phase8_1(Renamed(),alt)
assert "lot_@@fib@@" in alt.text and "CUSTOM CSV" in alt.text
class Notes(Source):
 def open(self,*a,**kw):return StringIO(raw.replace("Synthetic enriched","Other enriched"))
assert tuple(s.load_bio_stocks(Notes()))==S
import random
rng=random.Random(8101)
def vertices(z):
 lo,hi=zip(*z.comp)
 A,B=1-z.residual[1],1-z.residual[0]
 V={v for v in it.product(*z.comp) if A<=sum(v)<=B}
 for j in range(5):
  for v in it.product(*(z.comp[:j]+z.comp[j+1:])):
   for t in (A,B):
    q=t-sum(v)
    if lo[j]<=q<=hi[j]: V.add(v[:j]+(q,)+v[j:])
 assert V
 return sorted(V)
Vs=list(map(vertices,S))
for o in (O,U(Q(1,20))):
 r=s.bio_op_rows(L,C,o,S)
 sl=s.bio_op_depot_slacks(L,C,o,S,D,M)
 print("alpha",[(i,b*(1-o.delta_p if b>0 else 1+o.delta_p)/(b+sl[i]))
                  for i,(_,b) in enumerate(r) if i in (2,5,6,7,8,10) and b+sl[i]])
 print("scale",min((1+v/dot(map(abs,a),D.taus),i) for i,((a,b),v) in enumerate(zip(r,sl)) if dot(map(abs,a),D.taus)))
 assert min(sl)>=0
for j,V in enumerate(Vs):
 for f in [0,2000,10**9]+[Q(rng.randrange(20001),10) for _ in range(10)]:
  p,h=Q(21,200),Q(7,40)
  E=(9000,4000,4000,f,0)
  for k in (E,tuple(c-p*t for c,t in zip((0,4000,0,0,0),E)),
             tuple(c-h*t for c,t in zip((9000,0,0,0,0),E))):
   vals=[dot(k,v) for v in V]
   assert (min(vals),max(vals))==(s.b_slab_lower(k,S[j]),s.b_slab_upper(k,S[j]))
for n in range(1000):
 pick=rng.choice
 x=[u+pick((-t,t)) for u,t in zip(X,D.taus)]
 v=[dot(x,col) for col in zip(*(pick(V) for V in Vs))]
 lys,vit,af,don=[dot(x,[pick(z.traces[j]) for z in S]) for j in range(4)]
 a=1+pick((-1,1))*Q(1,20)
 f=pick((0,2000,Q(rng.randrange(20001),10)))
 F,P,H,T,W=v
 e=9000*F+4000*(P+H)
 k=e+f*T
 assert e<=k<=e+2000*T and a*k>=2125
 for q,num in [(Q(21,200),4000*P),(Q(7,40),9000*F)]:
  assert 0<=num-q*(e+2000*T)<=num-q*k<=num-q*e
 assert Q(1,4)<=sum(x)<=Q(13,20) and W<=Q(3,25)*sum(x) and af<=20*sum(x)
 assert a*lys>=Q(9,5) and 570<=a*vit<=3000 and a*don<=57 and a*x[4]<=Q(1,20)
 assert all(0<=w<=c-Q(1,200) for w,c in zip(x,C))
print("vertices",list(map(len,Vs)))
for caps,d in [(s.BASELINE_CAPS,Q(1,50)),(s.RESCUE_CAPS,Q(1,10))]:
 lp=s.build_bio_op_lp(L,caps,U(d),S)
 y=s.farkas_ray(lp)
 I=[i for i,v in enumerate(y) if v]
 assert min(y)>=0 and all(dot(y,a)==0 for a in zip(*lp.A)) and dot(y,lp.b)>0
 # b*(1-d^2) coefficients
 def poly(i):
  v=lp.b[i]
  if i in [2,5,6]: return [v*(1-d)]*2+[0]
  if i in [7,8,10]: return [v*(1+d),-v*(1+d),0]
  return [v,0,-v]
 B=[poly(i) for i in range(18)]
 c,b,a=[dot(y,r) for r in zip(*B)]
 print(c,b,a, -2*float(c)/(b+math.sqrt(b*b-4*a*c)))
 J=I[:-1]
 V=list(zip(*(s.solve_square([lp.A[i] for i in J],[B[i][k] for i in J]) for k in range(3))))
 def sign(t):
  w,v,u=t
  w,v=w-u*c/a,v-u*b/a
  return w>=0 if v==0 else (w>=0 or a*w*w-b*w*v+c*v*v<=0 if v>0 else w>=0 and a*w*w-b*w*v+c*v*v>=0)
 assert a>0 and b>0 and c<0 and not [i for i,t in enumerate(V+[[dot(r,col)-q for col,q in zip(zip(*V),z)] for r,z in zip(lp.A,B)]) if not sign(t)]
 seen=set()
 def search(J):
  if J in seen:return
  seen.add(J)
  z=s.LP([lp.A[i] for i in J],[lp.b[i] for i in J],[Q(1)]*7)
  if s.highs(z).status==0:
   x=s.solve_exact(z).x
   assert min(x)>=0 and all(dot(r,x)>=v for r,v in zip(z.A,z.b))
   return
  u=s.farkas_ray(z)
  assert min(u)>=0 and dot(u,z.b)>0 and all(dot(u,r)<=0 for r in zip(*z.A))
  K=[i for i,t in zip(J,u) if t]
  assert len(K)>=6
  for i in K:search(tuple(j for j in J if i!=j))
 search(tuple(range(18)))
 print(len(seen))
 y6=[0,0,17465,173600,0,0,0,0,221474,0,0,0,14098310,129153660,0,0,0,394770425]
 assert dot(y6,lp.b)>0 and all(dot(y6,r)<=0 for r in zip(*lp.A))
print('Gate 3 replay passed')
'@ | & 'C:\Users\bryan\anaconda3\python.exe' -B -
```
