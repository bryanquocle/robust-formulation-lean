# Phase 8 Gate 3 · Independent audit for Gemini

**Baseline** `f4ba6f2959cc8811ea4478e84d724b376ebf088d`, local main, descendant of spec freeze `1caf47d`. **Recommendation** Hold closeout for P8-01 through P8-04. Preserve the existing results as synthetic, conditional benchmarks pending adjudication. No production change was made.

**Bottom line.** The checked depot sheet satisfies the coded inequalities. It misses the cited Sphere vitamin A planning value at admissible inputs. The protein-share constraint has only 0.0001 kcal/person-day of cleared slack. The DON row covers a narrower exposure than the cited group guidance. Python can silently discard a valid inventory when building an LP. No false result was found for Lean's actual universally quantified slab or depot implications.

**Evidence conventions.** Attack means `audits/phase-8/Phase8Attack.lean`. Lean source references below are relative to `RobustFormulation/`. All code lines refer to the audited baseline or this attack file. Source links were checked December 15, 2026. Regulatory references are US-specific or international planning guidance as indicated. No field samples, process validation or individual dietary assessments were supplied. All sensitivities are deterministic stress tests.

## P8-01 · High · Sphere vitamin A reference changes the sheet verdict

**Source discrepancy** — `SPEC.md:245,272`, `audits/phase-8/Phase8-Spec-and-Handoff.md:7,43`, `BiosecurityRation.lean:97-118,598`, `Phase8Witnesses.lean:6-9,255-267`, `python/solve_and_emit.py:3753-3758,4413-4416`. Attack:20-29.

[Sphere Handbook 2018, Appendix 6, PDF page 260](https://spherestandards.org/wp-content/uploads/Sphere-Handbook-2018-EN.pdf#page=260) lists **550 µg** vitamin A for initial population planning. The model attributes 500 µg to that source. The table also pairs 2,100 kcal with 53 g protein (10%) and 40 g fat (17%). The model uses the percentages and has no separate gram floors. These are population planning quantities, not individual clinical targets.

At the declared sheet masses and simultaneous low vitamin A concentrations the modeled amount is 514.44 µg. At the low weighing corner it is 510.18 µg, **39.82 µg below 550**. Changing only the floor to 550 makes row 6 fail and the generic depot verdict indeterminate. This is a witness against this sheet, not an infeasibility proof for the revised problem. Even a hypothetical 2% loss of the low-corner amount leaves 499.9764 µg.

**Acceptance** — Correct the source attribution and distinguish a historical 500 µg house profile from a 550 µg Sphere-aligned rerun. Recheck all dependent objectives, certificates and margin text before changing the frozen contract. Retain both verdicts as regressions.

## P8-02 · High · Zero fiber energy is not conservative for minimum energy shares

**Model limitation** — `SPEC.md:242,245,258`, `BiosecurityRation.lean:264-276,543-545,594-596`, `Phase8Witnesses.lean:270-287`. Attack:31-53,173-181.

The coefficient scaling is correct. At [50,350,136.6,47.7,0,1.62,0] kg, the seven admissible lots in Attack attain row 3 jointly. The day supplies 58.169 g protein, 2,326.759 modeled kcal and 31.7538 g fiber. Protein energy is 232.676 kcal against a required 232.6759 kcal. The difference is **1/10000 kcal/day**, not 0.0001 percentage points.

Zero energy from fiber lowers the energy estimate but also lowers the denominator of the protein and fat shares. Using [FAO Food and Nutrition Paper 77, energy conversion factors](https://www.fao.org/fileadmin/templates/food_composition/images/Fenergymethods.pdf) as a sensitivity convention, 2 kcal/g fiber adds 63.5076 kcal. Protein then supplies about 9.73% of energy on this very same lot. This alternative does not assert a measured fermentability for these stocks. No fat-share failure is implied.

**Acceptance** — Explicitly scope the conservatism claim to the energy floor. Document a consistent nutrition convention and regress the same lot under both conventions. If robustness to energy-factor uncertainty is claimed, bound the denominator in the adverse direction and re-certify.

## P8-03 · High · Parent DON budget is narrower than JECFA group exposure

**Toxicology and scope** — `SPEC.md:248-249,255,272`, `BiosecurityRation.lean:103-113,548,600`, `Phase8Witnesses.lean:8-14,255-280`, `Phase8Regressions.lean:133-144`. Attack:55-58,183-187.

[JECFA meeting 72, 2010, DON assessment](https://cdn.who.int/media/docs/default-source/chemical-safety/arsenic/summary72-rev.pdf#page=11) sets a group PMTDI of 1 µg/kg body weight per day for DON, 3-acetyl-DON and 15-acetyl-DON. The committee had insufficient information to include DON-3-glucoside there. Do not silently treat all derivatives alike. The CSV and row 8 contain one DON field and §11 explicitly excludes modified forms. There is no background-diet budget.

At 59.99 µg/day only 0.01 µg/day remains for the 60 kg reference. A hypothetical 0.02 µg/day of additional group exposure exceeds it. A 55 kg reference has a 55 µg/day budget. Neither result predicts acute illness. A PMTDI is chronic guidance, not an acute threshold. [FDA's 2010 DON guidance](https://www.fda.gov/regulatory-information/search-fda-guidance-documents/guidance-industry-and-fda-advisory-levels-deoxynivalenol-don-finished-wheat-products-human) addresses finished wheat products for human consumption at 1 ppm. Applying that screening value to cornmeal, oil, premix and all other stocks is project policy.

**Acceptance** — Label the present row as a parent-only ration budget. Require documented analyte coverage, other dietary contributions, uncertainty and appropriate population assumptions for any group-PMTDI claim. Mark the expanded lot screen as a house rule. Preserve the separate treatment of DON-3-G.

## P8-04 · High · Valid cap iterators silently turn feasible LPs infeasible

**Python integration bug** — `python/solve_and_emit.py:4120-4129,4133-4137,4149-4161,4180-4194,4204-4219,4234-4249`, `BiosecurityRation.lean:590-603,1022-1031`. Attack:60-67,167-171 and replay.

Passing iter(BASELINE_CAPS) consumes it in validation. The second traversal sees no caps and bio_rows fills missing entries with zero. HiGHS changes from feasible to infeasible for slab, box and mass objectives. The scale builder likewise produces an infeasible instance. The explicit all-zero-cap ray in Attack proves infeasibility only for that accidentally substituted inventory. Lean rejects the same ray for baselineCaps. The production pipeline uses tuples.

The standalone row diagnostic also reports no failures when an eighth weight of 1 is appended to an otherwise feasible seven-stock vector. evaluate_bio correctly returns invalid. Passing an iterator of stocks or masses to bio_depot_failures gives spurious failures [1,2,5,6].

**Acceptance** — Materialize once at each public entry point, reuse the validated sequences, or reject single-use inputs explicitly. Require exact lengths before evaluating rows and matrix products. Test list, tuple and generator equivalence and malformed vectors. A changed inventory must never be inferred from a depleted iterator.

## P8-05 · Medium · The shock scenario binds inventory by position

**Binding gap** — `SPEC.md:251-254`, `BiosecurityRation.lean:500-508,539,603,758-762,1494-1507`, `Phase8Witnesses.lean:184-197,296-314`. Attack:69-80.

Replace position zero with the same lentil record already in position two. [51,349,137.6,50,0,1.6,0] kg passes generic depot and frozen-limit ration evaluation. Lentils total 0.1886 kg/person-day versus the original 0.15 allocation. The designated depot rejects the duplicate. Moving lentils into position zero and wheat into position two allows [190,349,0,50,0,1.6,0] under the unpermuted shock caps. The named, ordered shock certificate remains sound.

**Acceptance** — Keep intentional separate lots available generically. Require a stock-to-cap identity check or scenario wrapper for claims about a named inventory. Distinguish separately budgeted lots from duplicated records. Regress the permuted shock and same-name example.

## P8-06 · Medium · A scale optimum can have no valid exact depot sheet

**Domain mismatch** — `BiosecurityRation.lean:1227-1237,1251-1268,1286-1306,1328-1342`, `Phase8Witnesses.lean:223-236`, `python/solve_and_emit.py:4204-4231`. Attack:82-93.

The two-stock zero-cost witness has a second cap and tolerance both equal to 0.001 kg/day. The shifted cap requires x₂ ≤ 0 while the exact depot requires x₂ ≥ 0.001. Lean accepts the LP certificate at [0.52,0]. The corresponding [520,0] kg sheet is invalid and [520,1] is indeterminate. No target satisfies both requirements. The zero-cost objective only simplifies the dual. The incompatible inequalities do not depend on price.

**Acceptance** — Either restrict the executable optimum to x ≥ τ, or distinguish the shifted LP bound from deployability and check the domain before promotion. For an open bin, cap ≥ 2τ is necessary. Closed-bin clamping is correct. The published continuous witness separately checks its exact domain.

## P8-07 · Low · Custom zero energy makes percentage claims undefined

**API edge** — `BiosecurityRation.lean:481-488,542-545`. Attack:95-101.

With energy, lysine and vitamin A minima set to zero, a half-kilogram all-residual point verifies even though both positive share floors remain set. Both cleared inequalities reduce to zero ≥ zero. Positive total ration mass protects weighted averages, not division by energy. Default limits reject this ration.

**Acceptance** — Require positive energy for percentage interpretations or explicitly offer cleared-inequality semantics only when the floor is zero. Preserve negative-limit rejection.

## P8-08 · Medium · Lot screening does not certify sampling, legal status or shelf life

**Food-defense and regulatory scope** — `SPEC.md:248-250,255`, `BiosecurityRation.lean:103-113,451-467,565-581`, `Phase8Witnesses.lean:328-345`. Attack:103-107 and existing D1.

[FDA CPG 555.400](https://www.fda.gov/regulatory-information/search-fda-guidance-documents/cpg-sec-555400-aflatoxins-human-food) describes an enforcement action level and discretionary adulteration analysis. [21 USC §342(a)(1)](https://uscode.house.gov/us/usc/119-154/t21/s342/) supplies the statutory standard. It does not itself specify 20 ppb. [21 CFR 117.110(b)](https://www.ecfr.gov/current/title-21/section-117.110) addresses mixing lots with adulterating defects. A synthetic interval whose upper endpoint exceeds a screen is grounds for a conservative hold, not proof of an actual violation.

D1 remains invalid even with zero allocation. The weighted-average theorem requires nonnegative weights, accepted records, bounded traces and positive total mass. It does not authenticate incoming lots or establish representative sampling. [FAO sampling review](https://www.fao.org/4/x5036e/x5036E0e.htm) explains heterogeneous distribution. The moisture theorem is also a weighted average. Wheat and maize permit 13.5% and 13% moisture respectively (`data/biosecurity_ration_stocks.csv:2-3`). [FDA water activity guidance](https://www.fda.gov/inspections-compliance-enforcement-and-criminal-investigations/inspection-technical-guides/water-activity-aw-foods) distinguishes available water from bulk moisture.

**Acceptance** — Preserve the strict lot guard and D1 regression. Separate quarantine policy from legal findings, supplier/sampling assurance and validated storage conditions. Do not infer safety or shelf life from average concentrations.

## P8-09 · High operational sensitivity · Three different margins bind

**Physical limits** — `SPEC.md:259,272`, `Phase8Witnesses.lean:238-287`, `Phase8Regressions.lean:133-144`. Attack:31-58,109-115,173-187. These are out-of-box sensitivities, not failures within the proved domain.

| Constraint | Worst slack | Independent check |
|---|---:|---|
| Protein share, row 3 | 0.0001 kcal/day | The oil coefficient is −898.2. A further 1/8982 kg across the batch reaches equality, about 0.1113 g. Replay brackets it at 0.10 and 0.12 g. |
| Cornmeal, row 12 | 0 kg | 349 + 1 = 350 kg. A further 0.1 g fails row 12. |
| DON, row 8 | 0.01 µg/day | Reproduced the existing 1/28 kg wheat error boundary and 35/36 g regression. |
| Energy, row 2 | 0.1406 kcal/day | A 0.1% lower portion at the energy corner misses 2,100 kcal. |

At the protein corner a 0.000001 absolute decrease in corn protein, offset by fiber to preserve closure, already makes row 3 negative. It is outside the declared COA. The alternative protein-share equality distances are 1/475 kg less wheat, 1/926 kg more maize, 1/5358 kg less lentils or 1/1920 kg more premix. The maize stock cap binds first. Different rows can have different worst vertices. A grid is not an uncertainty budget.

The theorem divides total masses by 1,000. Even perfectly homogeneous food can be portioned unequally. Two portions at 99.9% and 100.1% preserve the mean. The larger portion can exceed the modeled DON budget at its corner. No measured scoop precision or field loss distribution is asserted.

**Acceptance** — Report all binding margins with units and their assumptions. Keep the original mathematical benchmark. Require independent evidence for scale error, representative COAs, portion control, storage and preparation before operational use. Regress the exact share corner and cap equality.

## P8-10 · Medium · Standalone compliance accepts an unrelated composition

**Theorem interface** — `BiosecurityRation.lean:298-321,536-560,568-581`. Attack:117-134.

Attack proves BioCompliant under default limits using a point stock with zero available carbohydrate and a supplied composition containing 73%. Its trace inputs are valid. The standalone predicate requires trace realization but takes the proximate list without an equivalent membership premise. The composition fails checkInBioSlab and the actual ration is indeterminate. BioSlabCompliant separately quantifies over admissible realizations, protecting the end-to-end proof.

**Acceptance** — Require an accompanying RealizesBio premise for standalone lot claims or provide a combined lot predicate. Preserve separate box and slab semantics. Do not treat this as a kernel contradiction.

## P8-11 · Low · Invisible-only identifier passes ingestion

**Data integrity** — `python/solve_and_emit.py:3955-3968,4252-4277,4380-4394`, `BiosecurityRation.lean:445-456,1469-1472`. Attack:136-138.

U+FE0F alone is a variation selector in category Mn. It evades the Cc/Cf and all-C/Z filters. The CSV loads and Tier 2 passes. Tier 3 rejects the substitution. NFC duplicates, tested controls, surplus fields and template substitution were otherwise handled correctly.

**Acceptance** — Require a visible base character or a documented stable identifier alphabet. Reject a variation-selector-only name while preserving legitimate combining marks attached to visible text.

## P8-12 · Medium · Nutrient proxies need explicit boundaries

**Nutrition and physical interpretation** — `SPEC.md:240-246,255`, `BiosecurityRation.lean:97-118,455-479,546-550,602`, `data/biosecurity_ration_stocks.csv:2-8`. Attack:82-86,103-107,140-144,183-187.

* [WHO/FAO/UNU TRS 935, Table 23](https://iris.who.int/handle/10665/43411) supports 30 mg lysine/kg/day for the adult reference, hence 1.8 g at 60 kg. The worst gross lysine margin is 0.9954 g/day. Containment in protein is correctly proved. It does not demonstrate absorbed lysine or the complete indispensable amino acid pattern. [FAO protein quality report](https://www.fao.org/ag/humannutrition/35978-02317b979a686a57aa4593304ffc17f06.pdf) distinguishes DIAAS and PDCAAS. Cooking retention, hydration, acceptability, other micronutrients and subgroup needs remain unverified.
* [IOM 2001, vitamin A](https://www.ncbi.nlm.nih.gov/books/NBK222318/) gives an adult UL of 3,000 µg/day for preformed vitamin A. Capping total RAE is conservative for that component, not a carotenoid UL. Intake from other sources and age-specific values still matter. The trace estimate below 0.03% describes these data, not a general invariant. A generic 400,000 µg/kg vitamin A point upper bound passes commodity validation. RAE is an activity unit and cannot automatically be counted as physical compound mass.
* [WHO 2015 free sugars](https://www.who.int/publications/i/item/WHO-NMH-NHD-15.3) targets less than 10% of total energy. The 50 g refined-sugar proxy fits the 2,100 kcal floor if that is the sole source. The verified toy commodity in Attack has no sugar role. If 12 percentage points of its available carbohydrate were free sugar, 62.4 g would exceed 10% of its 2,236 kcal. This is a missing-data example, not an assertion about the actual stocks.

**Acceptance** — Retain the explicit exclusions. Identify role, bioavailability and form assumptions in any adequacy claim. Require separate evidence for total free sugars, vitamin form and retention, nutrient quality and the intended beneficiary population.

## Independent controls and replay

The 42 stock/function pairs and 640 seeded synthetic slabs below matched exact rational vertex extrema. Each clipped edge fixes four coordinates, with the fifth ranging between feasible endpoints. Cases include signed coefficients and equality faces. This is finite corroboration, not a universal attainment proof. Positive and negative checks also cover closed-bin clamps, length and sign guards, designation, scale resizing, PoR, shape checks, shared constants, CSV precision and single-pass custom provenance. See Attack:146-171. The original six-file regeneration test at `python/test_solve_and_emit.py:1783-1796` compared each of two generations against the other and the checked-in bytes.

From repository root run the block via stdin in `C:\Users\bryan\anaconda3\python.exe -B -` with Anaconda Library\bin on PATH. The emitter is redirected to memory. Assertions reproduce behavior on this baseline and some should change after remediation.

```python
import sys,random,itertools,csv,unicodedata
from pathlib import Path
from io import StringIO
from unittest.mock import patch
from fractions import Fraction as F
from decimal import localcontext
from dataclasses import replace
sys.path.insert(0,'python')
import solve_and_emit as s
p=Path('data/biosecurity_ration_stocks.csv')
data=p.read_text(encoding='utf8')
S=tuple(s.load_bio_stocks(p))
L,C,P,B=s.DEFAULT_BIO_LIMITS,s.BASELINE_CAPS,s.DEFAULT_BIO_DEPOT,s.BIO_DEPOT_SHEET
D,G,H=s.check_designated_bio_depot_batch,s.check_bio_depot_batch,s.check_frozen_bio_depot_sheet
F0=F(0)
R=s.bio_rows(L,C,S)
def read(txt):
    with patch.object(Path,'open',lambda *a,**kw:StringIO(txt)):
        return tuple(s.load_bio_stocks(p))
def bounds(i):
    a,r=R[i]
    m=[b+(1000*t if v<0 else -1000*t) for b,t,v in zip(B,P.taus,a)]
    return m,s.dot(m,a)/1000-r
assert S==s.FROZEN_BIO_STOCKS and H(S,B)
assert s.bio_depot_failures(replace(L,min_vit_a_ug=550),C,S,P,B)==[6]
print('rows (slack per day)',[(i,str(bounds(i)[1])) for i in range(18)])
assert bounds(3)[1]==F(1,10000) and bounds(12)[1]==0
assert bounds(8)[1]==F(1,100)
for n in (2,3,4,5,6,7,8,9,12):
    v,r=R[n]
    corners=itertools.product(*[(b-1000*t,b+1000*t) for b,t in zip(B,P.taus)])
    assert min(s.dot(m,v)/1000-r for m in corners)==bounds(n)[1]
for j in (0,1,2,3,5):
    print("protein-share equality, extra kg bin",j,1000*bounds(3)[1]/abs(R[3][0][j]))
assert bounds(8)[1]*1000/abs(R[8][0][0])==F(1,28)
def delta(j,d): return tuple(v+(F(d) if k==j else 0) for k,v in enumerate(B))
for j,d,failed in [(3,'.0001',[]),(3,'.00012',[3]),(1,'.0001',[12]),
                   (0,'.035',[]),(0,'.036',[8]),(2,'.1',[])]:
    assert s.bio_depot_failures(L,C,S,P,delta(j,d))==failed
assert H(S,delta(2,'.1')) and not H(S,delta(2,'.01'))
assert not H(S,delta(4,'.1')) and not H(S,delta(6,'.1'))
assert G(L,C,S,replace(P,batch_persons=100),[b/10 for b in B])
assert not D(L,C,S,replace(P,batch_persons=100),[b/10 for b in B])
assert not D(L,s.RESCUE_CAPS,S,P,B)
# Container-dependent LP and diagnostic divergence
unit=[b/1000 for b in B]
assert s.evaluate_bio(L,C,S,unit)=='verified'
assert s.evaluate_bio(L,C,S,unit+[1])=='invalid'
assert s.bio_failed_rows(L,C,S,unit+[1])==[]
for box,mass in [(False,False),(True,False),(False,True)]:
    good=s.build_bio_lp(L,C,S,box,mass)
    wrong=s.build_bio_lp(L,iter(C),S,box,mass)
    assert good.b[11:]==[-c for c in C] and wrong.b[11:]==[0]*7
    assert s.highs(good).status==0 and s.highs(wrong).status==2
assert s.highs(s.build_bio_scale_lp(L,iter(C),S,P)).status==2
assert s.bio_depot_failures(L,C,iter(S),P,B)==[1,2,5,6]
assert s.bio_depot_failures(L,C,S,P,iter(B))==[1,2,5,6]
dup=(S[2],)+S[1:]
m=B[:3]+(F(50),)+B[4:]
assert G(L,C,dup,P,m) and not D(L,C,dup,P,m)
assert s.evaluate_bio(L,s.SHOCK_CAPS,(S[2],S[1],S[0])+S[3:],
       [F(v)/1000 for v in (190,349,0,50,0,F('1.6'),0)])=='verified'
# Structural, nominal, identity and immutability tests
def reject(f):
    try: f()
    except ValueError: return
    raise AssertionError('expected rejection')
w=S[0]
for a in [replace(w,comp=w.comp[:-1]),replace(w,comp=w.comp+(w.comp[0],)),
          replace(w,comp=((0,),)+w.comp[1:]),replace(w,traces=w.traces[:-1]),
          replace(w,traces=w.traces+((0,0),)),replace(w,traces=((0,0,0),)+w.traces[1:]),
          replace(w,residual=(0,)),replace(w,role='typo')]:
    assert not s.bio_line_valid(L,a)
    q=(a,)+S[1:]
    assert not G(L,C,q,P,B)
    reject(lambda:s.build_bio_lp(L,C,q))
    reject(lambda:s.build_bio_scale_lp(L,C,q,P))
for k in [(0,)*4,(0,)*6]: reject(lambda:s.b_slab_upper(k,w))
reject(lambda:s.nominal_bio(replace(w,nominal=w.nominal[:-1])))
assert s.bio_line_valid(L,s.nominal_bio(replace(w,trace_nom=(F(4),)+w.trace_nom[1:])))
for prec in (4,28,50):
    with localcontext() as ctx:
        ctx.prec=prec
        assert read(data.replace('0.018','1.8e-2',1))==S
        for v in ['NaN','Inf','0.018'+'0'*60+'1']:
            reject(lambda:read(data.replace('0.018',v,1)))
for t in [data.replace('protein_nom','missing',1),data.replace('notes','notes,extra',1),
          data.replace('DON bounds','DON bounds,extra',1),
          data.replace('wheat_flour','é').replace('cornmeal','e\u0301'),
          data.replace('wheat_flour','\u200b'),data.replace('wheat_flour','x\x81y')]:
    reject(lambda:read(t))
hidden=read(data.replace('wheat_flour','\ufe0f',1))
assert D(L,C,hidden,P,B) and not H(hidden,B)
from types import MappingProxyType
from dataclasses import fields,is_dataclass
def imm(v):
    if isinstance(v,(F,int,str,Path)): return
    if is_dataclass(v):
        assert v.__dataclass_params__.frozen and not hasattr(v,'__dict__')
        for f in fields(v): imm(getattr(v,f.name))
    elif isinstance(v,MappingProxyType):
        for a in v.values(): imm(a)
    else:
        assert isinstance(v,tuple),type(v)
        for a in v: imm(a)
for name,val in vars(s).items():
    if name.isupper() and ('BIO' in name or name.endswith('_CAPS')): imm(val)
class Sink(StringIO):
    def close(self): pass
sink=Sink()
txt=data.replace('wheat_flour','lot_@@nominal_float@@',1)
with patch.object(Path,'open',lambda self,mode,*a,**kw:sink if mode=='w' else StringIO(txt)):
    s.run_pipeline_phase8(p,Path('in-memory'))
assert 'CUSTOM CSV' in sink.getvalue() and '"lot_@@nominal_float@@"' in sink.getvalue()
print('controls passed')
# A 5-D vertex fixes at least four coordinates at interval endpoints.
def verify_extrema(obj,k):
    lo,hi,a,b=s.bio_slab(obj)
    V=[]
    for j in range(5):
        choices=[(lo[i],hi[i]) if i!=j else (F0,) for i in range(5)]
        for z in itertools.product(*choices):
            total=sum(z)
            x,y=max(lo[j],a-total),min(hi[j],b-total)
            if x<=y:
                v=s.dot(z,k)
                V.extend([v+x*k[j],v+y*k[j]])
    assert (min(V),max(V))==(s.b_slab_lower(k,obj),s.b_slab_upper(k,obj))
K=list(s.BIO_K.values())+[s.bio_prot_share_k(L.min_prot_share),s.bio_fat_share_k(L.min_fat_share)]
for obj in S:
    for k in K: verify_extrema(obj,k)
rng=random.Random(801)
for n in range(640):
    z=[F(rng.randrange(0,155),1000) for _ in range(5)]
    iv=tuple((v*F(rng.randrange(11),10),v+F(rng.randrange(190),1000)) for v in z)
    rem=1-sum(z)
    r=(rem,rem) if n%4==0 else (rem/2,(1+rem)/2)
    k=K[n%len(K)] if n%3 else [F(rng.randint(-90,90),7) for _ in z]
    verify_extrema(replace(S[0],comp=iv,residual=r),k)
print('42 stock rows and 640 seeded exact extrema pairs matched')
```
