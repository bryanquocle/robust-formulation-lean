# Phase 7 Gate 3 · CPG bar audit

**Baseline** `67744198ae675098ba6ac65fea57bbae961b6a5a` on local main. **Recommendation** Hold Python parity and label-readiness sign-off pending P7-01 and P7-02. Resolve regeneration and reference integrity before relying on regenerated frozen results. Gemini owns dispositions.

**Soundness** No counterexample surfaced to the stated Lean implications, designated PoR binding, or seven-coordinate endpoint inequalities. A successful check certifies the implemented inequalities for the supplied inputs. The most consequential gaps are a Python false pass and a frozen sodium declaration unreachable by ordinary rounding anywhere in the modeled batch box.

**Reproduction** `lake build` passed 50 jobs with zero warnings. `lake env lean RobustFormulation/AxiomAudit.lean` reported 684 results with standard axioms only. Anaconda SciPy 1.7.1 ran all 104 tests with zero skips. `lake env lean audits/phase-7/Phase7Attack.lean` compiled cleanly. Production Lean references below are relative to `RobustFormulation/`. Attack refers to `audits/phase-7/Phase7Attack.lean`. Python-only paths are exercised in the appendix. FDA references are primary eCFR sections and FDA guidance checked December 15, 2026.

## P7-01 · High · Python dimension check permits phantom protein

**Input validation** — `python/solve_and_emit.py:1329-1341,2622-2634,2869-2879,2933-2943,2990-3029,3031-3054,3071-3090`, `CpgLabeling.lean:50-74,153-154,573-585`, Attack:17-34.

Move the salt moisture interval to an eighth coordinate and put [0,0] in position seven. The line check sums eight intervals. The objective uses seven via zip. The first seven now sum to zero against a minimum 0.002. Python computes a **0.002 protein lower bound for salt** even though its protein interval is [0,0]. Both LP variants, the scale LP and Tier 2 accept this shape. Six-coordinate inulin also passes. The CSV schema and ordinary Tier 3 comparison exclude these substitutions.

Change the frozen sheet by +0.1 kg oats and −0.1 kg cocoa. With correct records only row 15 fails. With malformed salt Tier 2 returns true. Lean rejects the seven-field projection as empty, and gives indeterminate on the real sheet. The admissible weighing [289.9,17.8,39.8,28.3,10.1,111.5,2.65] kg and Attack's closed minimum-protein lot give 800056/250025 g per bar, below 3.2 g.

**Accept when** all direct preflights and builders reject wrong coordinate counts, malformed interval pairs and mismatched coefficient widths before reduction. Test the six- and eight-coordinate examples and preserve the true row 15 rejection.

## P7-02 · High · No modeled frozen lot rounds to 120 mg sodium

**Regulatory interpretation** — `SPEC.md:202-211,228`, `CpgLabeling.lean:89,388-404,548-556`, `Phase7Witnesses.lean:1-10,133-136,177-184,206-228`, Attack:36-51.

The fixed sheet verifies. Even overestimating sodium by using every upper mass in the numerator and every lower mass in the denominator gives only **1037608/9939 mg < 104.4 mg** per 40 g. Reaching the nearest-5-mg bin for 120 requires at least 117.5 mg. The nominal inputs demonstrate the wider distinction.

| Per 40 g | Nominal calculation | Ordinary rounded amount | Panel |
|---|---:|---:|---:|
| Sodium | 93.128 mg | 95 mg | 120 mg |
| Saturated fat | 0.524928 g | 0.5 g | 1 g |
| Dietary fiber | 7.0758 g | 7 g | 6 g |
| Calories | 124.2638 kcal | 120 kcal | 120 kcal |

The checker validates grid membership and directional tolerances. B1 even verifies 5.6 g with a zero declaration because that value disables the Class I floor. The same B1 blend fails the six-gram floor. [§101.9(c)(1),(2),(4),(6) and (g)(2)–(7)](https://www.ecfr.gov/current/title-21/section-101.9) distinguish declaration rules from composite compliance, analytical variability and reasonable deviations under good manufacturing practice. The comparison establishes a rounding mismatch. It does not by itself establish misbranding or select the proper commercial declaration.

**Accept when** document the panel as a tolerance challenge, explicitly distinguish a representative-basis rounding check from robust enforcement bounds, and prevent a disabled declaration from being interpreted as a truthful zero. Regress the unreachable sodium bin and B1. Do not silently change frozen targets.

## P7-03 · Medium · Generic serving size substitutes for RACC

**Regulatory interpretation** — `SPEC.md:202-210`, `CpgLabeling.lean:395-404,548-556,1285,1320-1331`, Attack:53-65.

A synthetic point blend at 30 g passes the generic evaluator. It contains 2.7 g fat and 120 mg sodium per 30 g, but 4.5 g and 200 mg per 50 g. If used for a small-RACC food this would fail the additional tests in [§101.61(b)(4)](https://www.ecfr.gov/current/title-21/section-101.61) and [§101.62(b)(2)](https://www.ecfr.gov/current/title-21/section-101.62). The trigger is **RACC ≤30 g or ≤2 tablespoons**, not simply a small serving. The separate low-fat test matters for the [§101.54(d)(1) fiber disclosure](https://www.ecfr.gov/current/title-21/section-101.54).

For the actual [§101.12 Table 2 grain bar](https://www.ecfr.gov/current/title-21/section-101.12) the RACC remains 40 g. That same composition supplies 160 mg sodium per RACC. Frozen limits reject it and Tier 2 rejects the altered serving. No small-RACC clause is missing from the designated 40 g scenario.

**Accept when** constrain regulatory use to the stated 40 g profile or model RACC independently of labeled serving, including the applicable 50 g tests. Keep generic scenario analysis distinguishable.

## P7-04 · Medium · A valid identifier is rewritten by the emitter

**Binding** — `python/solve_and_emit.py:2267-2289,2811-2825,3110-3112,3119-3123,3137-3140,3167-3171,3189-3195`, `Phase7Witnesses.lean:1-8,22-30,59-64,173-181`, Attack:67-71.

Rename oats to `lot_@@nominal_float@@`. The CSV accepts it. In a full in-memory run the emitted identifier becomes `lot_2.242913`. The template inserts serialized data and later replaces tokens inside that data. Lean accepts the changed name. The emitter uses the designated test on the loaded inputs and generates its own bars7, so generation from custom CSV does not independently authenticate the canonical CSV named in the header. Existing checked-in witnesses are unaffected.

**Accept when** replace only placeholders in the original template, preserve identifiers byte-for-byte through generation or reject reserved syntax upfront, and separate custom provenance from frozen generation. Regress the full emitter with that name and require byte-identical canonical output.

## P7-05 · Medium · Python's frozen reference has a writable alias

**Binding** — `python/solve_and_emit.py:2622-2679,2706-2784,3071-3090`, `python/test_solve_and_emit.py:1068-1084`, `CpgLabeling.lean:1282-1285,1320-1331`, Attack:48-55,73-76.

The public tuple and mapping containers resist ordinary edits. However, vars(DEFAULT_CPG_LABEL) returns the live attribute dictionary shared by DEFAULT_CPG_LIMITS. Editing its protein entry to 3 in an export or what-if dictionary makes Tier 3 accept P7-01's risky sheet with **unaltered frozen ingredients**. Restoration returns false. Lean accepts the relaxed generic scenario and rejects designation. This requires in-process mutation of a live object. A CSV alone cannot perform it.

**Accept when** detached export edits cannot change the benchmark. Use records without exposed mutable instance dictionaries or check against an independently reconstructed reference. Include a same-process negative test with restoration. Do not claim protection against arbitrary Python code.

## P7-06 · Medium · Nutrient eligibility and classification are external assumptions

**Regulatory interpretation** — `SPEC.md:198,206-213`, `data/cpg_bar_ingredients.csv:3-4`, `CpgLabeling.lean:109-121,274-281,395-403,418-428`, Attack:36-46,78-84.

* The nominal sheet counts 7.0758 g fiber. If the oat-hull contribution does not qualify, 4.37196 g remains, below the [§101.54(b) high threshold](https://www.ecfr.gov/current/title-21/section-101.54). Excluding only chicory leaves 5.88556 g, above 5.6 but below 6. These are sensitivity cases. [§101.9(c)(6)(i)](https://www.ecfr.gov/current/title-21/section-101.9) distinguishes intrinsic intact material from qualifying isolated or synthetic carbohydrates. [FDA's dietary fiber guidance](https://www.fda.gov/food/nutrition-food-labeling-and-critical-foods/questions-and-answers-dietary-fiber) describes enforcement discretion including inulin-type fructans and certain mixed plant cell wall fibers. A role or trade name cannot establish the particular ingredient's qualification.
* [§101.9(g)(3)–(4)](https://www.ecfr.gov/current/title-21/section-101.9) supports the combined Class I treatment where an exogenous nutrient source is added. Protein naturally present in an added ingredient can remain Class II. The nominal 3.997072 g clears 3.2 g but falls short of 4 g if an exogenous protein source changes classification. No such change is alleged here. The no-claim shorthand in SPEC:207 also omits the low-quality provision of §101.9(c)(7), including a score below 20% for adults and ages four and older.
* [§101.9(c)(1)(i)(C)](https://www.ecfr.gov/current/title-21/section-101.9) supports 9,9,4,4,2,0,0 conditional on correctly partitioned digestible carbohydrate, soluble and insoluble nondigestible fractions and no unmodeled sugar alcohols. Energy assignment is distinct from eligibility to declare fiber. [§101.13(h)(1)](https://www.ecfr.gov/current/title-21/section-101.13) includes cholesterol above 60 mg. The theorem covers three nutrients only and SPEC explicitly excludes cholesterol. It cannot clear all disclosure duties.

**Accept when** identify the eligibility, provenance, class and energy assumptions beside the modeled claims. Preserve the three-nutrient scope and require separate evidence for cholesterol and protein-quality applicability before commercial interpretation.

## P7-07 · Low · Identifier hygiene and exact-header claims exceed validation

**Input validation** — `SPEC.md:218`, `CpgLabeling.lean:568-579,597-601,1294-1301`, `python/solve_and_emit.py:2786-2808,2811-2825,2928-2943,3065-3083`, Attack:86-93.

Lean and Python runtime trim agree on space, tab, CR and LF. Both retain vertical tab, form feed and NBSP. Direct designation accepts an NBSP-only identifier and distinct composed/decomposed é aliases. CSV rejects these but accepts a zero-width-space-only name, internal U+0081, an unknown header and a surplus row cell. Required header membership is weaker than the documented exact schema. Ordinary backslash and quote escaping is separate from P7-04.

**Accept when** document or align runtime/CSV normalization. Reject invisible-only IDs, unintended controls and ambiguous duplicates on the designated input path. Define optional notes explicitly and reject unexpected fields or document permissive ingestion.

## P7-08 · Advisory · Protein margin is exhausted by 48.421 g of additional almond shortfall

**Physical limitation** — `SPEC.md:217-218,227`, `Phase7Witnesses.lean:133-143,161-171`, `python/solve_and_emit.py:3141-3147`, Attack:19-34,95-100.

All 128 weighing corners reproduce the minimum 800172/250025 g per 40 g. At 500.05 kg the remaining protein mass above 8% is 0.0046 kg. At the low-protein lot each extra kg of almond underdelivery consumes 0.175 − 0.08 = 0.095 kg slack after normalization. Equality occurs at 23/475 kg beyond the lower endpoint (total almond error about −548.421 g). A further shortfall of 48 g beyond the box passes and 49 g fails. This is the smallest single-bin adverse displacement from the worst vertex. The exact equality distances in CSV order, in kg, are 23/160, 23/400, 23/350, 23/450, 23/475, 23/375, 23/400. Reduce oats, cocoa or almond, increase any other bin.

**Accept when** retain the sensitivity witness and condition any operating claim on the weighing envelope, homogeneous mix, yield and supplier bounds. There is no in-box failure here.

## P7-09 · Informational · Binding and soundness controls

**Scope** — `CpgLabeling.lean:615-624,718-721,982-1005,1021-1024,1181-1216,1279-1339`, `Phase7Witnesses.lean:59-64,173-184`, `python/solve_and_emit.py:3006-3010,3071-3090`, Attack:102-143.

* FrozenCpgBenchmark fixes limits only. Zero-cost substituted oats and off-grid normalized weights pass. Tier 2 fixes profile, ordered roles, distinct trimmed names and grid, while allowing new COAs and costs. Tier 3 binds ingredients. Moving 0.1 kg from oats to cocoa passes Tier 3, so it certifies qualifying sheets rather than equality to the published mass vector. Moving 0.01 kg passes only the generic path. A 50 kg fractional resize passes generically, fails with original absolute errors, and is invalid under designation.
* A closed but out-of-COA nominal point builds as an independent Python point LP. The Lean PoR path rejects it, bad sodium, positive epsilon and certificate substitution. No PoR bypass was found. Valid zero weights survive. Negative weights and sodium above minimum ash fail. An exact in-box seven-part nominal plus residual supplies a feasible point, so a truly empty slab is unreachable through valid CSV. Direct malformed boxes remain relevant.
* Both kernel bounds for all 42 ingredient/function pairs match exact vertex extrema. The Python mirror also matched 600 seeded slabs, including 300 Atwater cases, signed vectors and equality faces. A vertex either lies at a box corner or fixes all but one coordinate on a sum face. The replay enumerates both endpoints of each clipped edge. Finite checks do not prove a universal attainment theorem.

**Accept when** keep the separate contracts explicit. Use vector equality only for a claim of reproducing the exact published sheet. Preserve current PoR and dimension guards.

## Python replay

From repository root run the following block on stdin with `C:\Users\bryan\anaconda3\python.exe -B -` and its `Library\bin` on PATH. The full emitter writes to an in-memory sink only. The mutation test restores its reference in a finally block.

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
p=Path('data/cpg_bar_ingredients.csv')
data=p.read_text(encoding='utf8')
I=tuple(s.load_cpg_ingredients(p))
L,B,T=s.DEFAULT_CPG_LIMITS,s.CPG_BATCH_SHEET,s.DEFAULT_CPG_TAUS
D,G,H=s.check_designated_cpg_batch,s.check_cpg_batch,s.check_frozen_cpg_batch_sheet
def read(txt):
    with patch.object(Path,'open',lambda *a,**kw:StringIO(txt)):
        return tuple(s.load_cpg_ingredients(p))
assert I==s.FROZEN_CPG_INGREDIENTS and H(I,B)
x=list(B)
x[0]+=F('.1')
x[3]-=F('.1')
assert s.cpg_batch_failures(L,I,x)==[15]
salt=I[-1]
bad=I[:-1]+(replace(salt,comp=salt.comp[:6]+((F(0),F(0)),salt.comp[-1])),)
short=I[:1]+(replace(I[1],comp=I[1].comp[:-1]),)+I[2:]
for z in (bad,short):
    assert D(L,z,B) and not H(z,B)
    for box in (False,True): s.build_cpg_lp(L,z,box)
    s.build_cpg_scale_lp(L,z,T)
assert D(L,bad,x) and not H(bad,x)
assert s.g_slab_lower(s.CPG_K["prot"],bad[-1])==F('.002')
def reject(f):
    try: f()
    except ValueError: return
    raise AssertionError("expected rejection")
for z in (I[:1]+(replace(I[1],role='invalid'),)+I[2:],
          I[:-1]+(replace(salt,sodium=(F(0),F('.9921'))),)):
    assert not G(L,z,B)
    for box in (False,True): reject(lambda:s.build_cpg_lp(L,z,box))
    reject(lambda:s.build_cpg_scale_lp(L,z,T))
for t in (T[:-1],T+(0,),(-T[0],)+T[1:],(F(1),)*7):
    assert not G(L,I,B,t)
    reject(lambda:s.build_cpg_scale_lp(L,I,t))
n=I[0].nominal
z=replace(I[0],nominal=n[:2]+(F('.2'),F('.5'))+n[4:])
assert z.nominal[2]>z.comp[2][1]
s.build_cpg_lp(L,[s.nominal_cpg(i) for i in (z,)+I[1:]])
assert G(L,I,[b/10 for b in B],batch=50) and not D(L,I,[b/10 for b in B],batch=50)
assert not G(L,I,[b/10 for b in B],[t*10 for t in T],50)
for d in (F('.01'),F('.1')):
    y=list(B)
    y[0]-=d
    y[3]+=d
    assert G(L,I,y) and H(I,y)==(d==F('.1'))
assert not D(L,I,B,(F(0),)*7)
assert D(L,(replace(I[0],cost=0),)+I[1:],B)
assert not H((replace(I[0],cost=0),)+I[1:],B)
for k in ('fat','sfat','prot','fib','kcal'):
    print(k,sum(b*s.dot(i.nominal,s.CPG_K[k]) for b,i in zip(B,I))*F(40,500))
assert 80*sum(b*i.sodium_nom for b,i in zip(B,I))==F(11641,125)
pmin=[s.g_slab_lower(s.CPG_K['prot'],i) for i in I]
worst=min((40*s.dot(pmin,m)/sum(m),m) for m in itertools.product(
    *[(b-500*t,b+500*t) for b,t in zip(B,T)]))
assert worst[0]==F(800172,250025)
slack=s.dot(pmin,worst[1])-F('.08')*sum(worst[1])
assert slack/max(abs(c-F('.08')) for c in pmin)==F(23,475)
print('one-line extra kg to equality', [slack/abs(c-F('.08')) for c in pmin])
# Root containers, nested constants, and mutable attribute dictionaries
from types import MappingProxyType
from dataclasses import fields,is_dataclass
def audit(v):
    if isinstance(v,(str,int,F,Path)): return
    if is_dataclass(v):
        assert v.__dataclass_params__.frozen
        for f in fields(v): audit(getattr(v,f.name))
    elif isinstance(v,MappingProxyType):
        for w in v.values(): audit(w)
    else:
        assert isinstance(v,tuple),type(v)
        for w in v: audit(w)
for key,value in vars(s).items():
    if 'CPG' in key and key.isupper(): audit(value)
alias=vars(s.DEFAULT_CPG_LABEL)
old=alias['protein']
try:
    alias['protein']=F(3)
    assert H(I,x)
finally:
    alias['protein']=old
assert not H(I,x)
# Precision, special values, headers, identifiers
for prec in (4,28,50):
    with localcontext() as c:
        c.prec=prec
        assert read(data.replace('0.053','5.3e-2',1))==I
        for v in ('NaN','Inf','-Inf','0.053'+'0'*60+'1'):
            reject(lambda:read(data.replace('0.053',v,1)))
reject(lambda:read(data.replace('protein_nom','missing',1)))
assert read(data.replace('notes','notes,extra',1))==I
assert read(data.replace('crop-year COA bounds','crop-year COA bounds,extra',1))==I
for name in ('\v','\f','\xa0','\u200b'):
    assert D(L,(replace(I[0],name=name),)+I[1:],B)
    t=data.replace('rolled_oats',name,1)
    if name=='\u200b': assert read(t)[0].name==name
    else: reject(lambda:read(t))
reject(lambda:read(data.replace('rolled_oats','é').replace('chicory_inulin','e\u0301')))
assert D(L,(replace(I[0],name='é'),replace(I[1],name='e\u0301'))+I[2:],B)
for name in ('x"y','x\\y','x\ty'): reject(lambda:read(data.replace('rolled_oats',name,1)))
assert read(data.replace('rolled_oats','x\u0081y',1))[0].name=='x\u0081y'
assert s.lean_str('\v\f\xa0\u200b')==r'"\x0b\x0c\xa0\u200b"'
# Valid profile, grid and nominal controls
assert not G(L,I,B[:-1]) and not G(L,I,B+(0,))
assert not G(L,I,[-m for m in B]) and not G(L,I,B,batch=501)
assert not D(L,I[::-1],B)
for field,value in [('serving',0),('calories',123),('total_fat',F('2.3')),('sodium_mg',117)]:
    lbl=replace(L.label,**{field:value})
    assert not s.cpg_label_valid(lbl)
    assert not G(replace(L,label=lbl),I,B)
for role in ('grain_base','bad-role'):
    q=replace(I[1],name=I[0].name,role=role)
    assert not G(L,(I[0],q)+I[2:],B)
assert s.cpg_line_valid(replace(salt,sodium=(F(0),salt.residual[0])))
assert not s.cpg_line_valid(replace(salt,comp=((F(0),F(0)),)*7))
def point(i):
    return replace(i,comp=tuple((v,v) for v in map(F,('.07','.02','.12','.38','.21','0','.15'))),
                   residual=(F('.05'),)*2,sodium=(F('.004'),)*2)
small=tuple(map(point,I))
thirty=replace(L,label=replace(L.label,serving=F(30)))
assert G(thirty,small,B) and not D(thirty,small,B) and not G(L,small,B)
class Sink(StringIO):
    def close(self): pass
sink=Sink()
changed=data.replace("rolled_oats","lot_@@nominal_float@@",1)
assert read(changed)[0].name=='lot_@@nominal_float@@'
with patch.object(Path,'open',lambda self,mode,*a,**kw:sink if mode=='w' else StringIO(changed)):
    out=s.run_pipeline_phase7(p,Path("memory-only"))
print(sink.getvalue().split('def bars7')[1][:80])
assert 'lot_2.242913' in sink.getvalue()
# Independent exact vertex oracle. Integer units of 1/1000, objective in thirds.
rng=random.Random(6774419)
def extrema(lo,hi,a,b,k):
    vals=[]
    for j in range(7):
        others=[(lo[i],hi[i]) if i!=j else (0,) for i in range(7)]
        for z in itertools.product(*others):
            d=sum(z)
            left,right=max(lo[j],a-d),min(hi[j],b-d)
            if left<=right:
                v=sum(u*w for u,w in zip(z,k))
                vals.extend([v+k[j]*left,v+k[j]*right])
    return F(min(vals),3000),F(max(vals),3000)
def pair(obj,k):
    v=tuple(F(t,3) for t in k)
    return s.g_slab_lower(v,obj),s.g_slab_upper(v,obj)
for n in range(600):
    t=[rng.randrange(1,115) for _ in range(7)]
    lo=[rng.randint(0,x) for x in t]
    hi=[rng.randint(x,x+90) for x in t]
    a,b=(sum(t),sum(t)) if n%5==0 else (rng.randint(sum(lo),sum(t)),rng.randint(sum(t),min(1000,sum(hi))))
    k=[27,27,12,12,6,0,0] if n%2==0 else [rng.randint(-27,27) for j in t]
    obj=replace(I[0],comp=tuple((F(l,1000),F(h,1000)) for l,h in zip(lo,hi)),
                residual=(1-F(b,1000),1-F(a,1000)),sodium=(F(0),F(0)))
    assert pair(obj,k)==extrema(lo,hi,a,b,k)
for obj in I:
    lo,hi,a,b=s.cpg_slab(obj)
    def unit(x):
        assert (1000*x).denominator==1
        return int(1000*x)
    for v in s.CPG_K.values():
        k=[int(3*x) for x in v]
        assert pair(obj,k)==extrema(list(map(unit,lo)),list(map(unit,hi)),unit(a),unit(b),k)
print("600 random + 42 benchmark pairs passed")
```
