# Phase 6 Gate 3 audit for Gemini

**Base** `c13829253cd6b256073bfa43b3bfe9a0b9c86599` on local main. **Recommendation** Hold designated-sheet and Python parity sign-off for P6-01 through P6-04. I found no violation of Lean's stated soundness implications or counterexample to the frozen silo witness. The strongest failures arise when a caller interprets the designated verdict as certifying a specific stream, device or regulatory profile.

All items await Gemini adjudication. Source lines refer to the base commit. Lean production paths below are relative to `RobustFormulation/`. Attack means `audits/phase-6/Phase6Attack.lean`. Run `lake env lean audits/phase-6/Phase6Attack.lean` from the repository root. Python-only behaviors are exercised in the replay below. Lean checks their exact counterparts and distinguishes assumptions from conclusions.

## P6-01 · High · Designation follows positions even when the meters move to different streams

**Evidence** — `SPEC.md:175,185`, `audits/phase-6/Phase6-Spec-and-Handoff.md:58`, `DairyStandardization.lean:378-388,815-820,1035-1066`, `Phase6Witnesses.lean:18-24,48-52,122-144`, `python/solve_and_emit.py:2172-2178`, `python/test_solve_and_emit.py:725-729`, Attack:7-36,56-58,122-127.

Swap cream and NFDM along with their masses. In order [raw, skim, NFDM, condensed, cream], [9280,667,0,40,13] kg is designated verified. Restore canonical order [9280,667,13,40,0] and row 5 fails. The unchanged tolerance list gave cream zero error. At the original device errors [−10,+10,−2,+2,0] kg, the admissible Case B lot gives **3.244855% milkfat**. With nonzero targets ≥ tolerance on every line, [9206,747,10,18,19] in swapped order also passes, while the correctly metered lot reaches 3.243505%.

A second skim line can occupy the fifth slot and receive 100 kg at zero error. An exact conflicting duplicate fails, but a trailing space evades string equality on direct inputs. The CSV path strips names. Independently, the caller can supply 3.20% fat and 11.90% total-solids floors and get a designated pass on P6-03's risky sheet.

**Impact** — The theorem quantifies over caller-supplied limits and streams. It certifies their positional error model. The literal five-entry, 1 kg contract holds. A downstream user cannot infer the frozen FDA floors or correct equipment assignment from that verdict alone. The frozen PoR wrapper already binds its data.

**Acceptance** — Bind a benchmark verdict to default limits, canonical ordered stream metadata and device assignment in both languages. Reject swapped streams, aliases, substituted splits and relaxed limits under that designation. Retain legitimate split lots and custom limits in generic APIs. Keep the frozen sheet verified.

## P6-02 · High · Python can silently omit water, and both checkers trust impossible role metadata

**Evidence** — `SPEC.md:169,176,188`, `DairyStandardization.lean:28-45,64-75,277-282,298-310,374-376`, `Phase6Witnesses.lean:177-190`, `python/solve_and_emit.py:1907-1924,1993-1994,2062-2066,2087-2097,2100-2106,2137-2146`, Attack:38-46.

Replace the fifth stream with 100% water and use [9387,562,5,36,10] kg. Correct Python role `added_water` fails only row 2. With Lean's spelling `addedWater` the in-memory Python API accepts the unknown string, all role indicators are zero for that line, and designation passes. CSV validation rejects unknown roles. Lean's enum precludes this spelling error.

A second witness uses a recognized `nfdm` tag on the same pure water. Both checkers verify and count zero added water. The role is inconsistent with the [5% moisture ceiling for nonfat dry milk in 21 CFR 131.125(a)](https://www.law.cornell.edu/cfr/text/21/131.125). [21 CFR 131.110(a)](https://www.law.cornell.edu/cfr/text/21/131.110) lists permitted adjustments and sets the final packaged beverage composition floors. A zero tagged-water sum alone cannot establish ingredient identity or origin.

**Acceptance** — Reject unknown roles before all Python row, LP and batch operations. Regress both spellings. Require verified source metadata or explicit role sanity checks for designated inputs, including exclusion of pure water as NFDM. State the ingredient-identity trust boundary. Preserve the correctly tagged Case D rejection.

## P6-03 · High · A mutable Python list is both the selected profile and its reference

**Evidence** — `python/solve_and_emit.py:1945-1949,2149-2158,2163-2178,2213-2216`, `python/test_solve_and_emit.py:675-678,715-729`, `DairyStandardization.lean:815-820,1038-1056`, Attack:48-55.

Take an alias to DEFAULT_DAIRY_TAUS and replace its contents with five zeros. No function or checker replacement is required. The designated Python call with omitted taus now accepts [9386,583,5,26,0] kg. Restoring the list recovers failures on rows 5 and 8. Lean verifies this generic zero-error model, rejects that profile as designated, and gives indeterminate under the actual default. The admissible [9376,593,3,28,0] kg weighing on caseBLot gives **3.249665%** milkfat.

**Impact** — A caller modifying a shared list to run a what-if analysis can silently disable metering for subsequent checks in the same process. The attack requires a prior in-place edit. A fresh frozen run remains unaffected.

**Acceptance** — Use immutable canonical values and independent working copies. Test that editing a caller's copy cannot alter subsequent defaults, explicit zeros fail designation, and the risky sheet remains rejected after repeated calls.

## P6-04 · Medium · Decimal addition rounds away impossible closure

**Evidence** — `SPEC.md:176`, `audits/phase-6/Phase6-Spec-and-Handoff.md:94`, `python/solve_and_emit.py:43-55,1995-2010,2016-2023,2062-2066,2115-2117,2197-2201`, `python/test_solve_and_emit.py:680-700`, `DairyStandardization.lean:98,374-376,751-754,780-783`, Attack:60-69.

Add 10⁻³¹ to raw fat_nom. Decimal construction preserves it but summing under the default precision returns one. The validated, loaded Fraction nominal sums to 1 + 10⁻³¹. Collapse all three intervals to that point and the CSV loader even accepts an empty equality slab. Lean and the downstream Fraction line check reject it.

**Impact** — The exact ingestion promise fails independently of solver tolerances. Downstream rejection prevents a false frozen certificate. The mismatch is an arithmetic contract issue, not a claim about instrument resolution.

**Acceptance** — Use context-independent exact sums for nominal, lower and upper closure. Both mutated inputs must fail during CSV validation at ordinary and deliberately reduced Decimal precision. Keep boundary-touching valid slabs.

## P6-05 · Medium · Closed-chute assumptions survive opening the chute, with little fat margin

**Evidence** — `SPEC.md:175,184-185`, `DairyStandardization.lean:813-820,937-966,1045-1056`, `Phase6Witnesses.lean:116-144`, `Phase6Regressions.lean:136-146`, `python/solve_and_emit.py:1945-1949,2172-2178`, Attack:71-81,116-120.

[9387,582,5,25,1] kg verifies with **1 kg NFDM** on a chute assigned exact zero error because it was unused. Giving it a hypothetical ±1 kg error makes rows 5, 6 and 8 fail. Attack checks an admissible low-fat weighing for that alternative profile.

On the original sheet, [9377,592,3,28,0] kg at the simultaneous minimum-fat lot leaves 0.0005 kg (0.5 g) of milkfat above the floor. Reducing cream from 3 to 2.998 kg gives 8124993/249999950 < 13/400 after renormalization. This last weighing exceeds the declared error by 2 g. It is a sensitivity test outside the theorem. No actual meter error rate was assumed.

**Impact** — A 1 kg setpoint grid establishes neither dosing accuracy nor finished-package assay performance. [§131.110(a),(d)](https://www.law.cornell.edu/cfr/text/21/131.110) covers packaged beverage milk and specified analytical methods. The generated exclusions at `Phase6Witnesses.lean:4-8` are appropriate.

**Acceptance** — Under a closed-chute designation require zero powder mass. A positive dose needs its own justified error profile. Preserve the honest in-box and just-outside controls. Require evidence of the stated absolute error envelope before describing the synthetic sheet as plant validated.

## P6-06 · Low · Case B log names the wrong optimum and §9 still leaves row 2 unshifted

**Evidence** — `DECISIONS.md:94` items 2 and 6, `SPEC.md:174-175,186`, `DairyStandardization.lean:822-835`, `Phase6Witnesses.lean:148-160`, `python/solve_and_emit.py:2120-2134,2218-2219`, Attack:83-91.

On caseBLot the slab optimum reaches exactly 13/400. The **nominal** optimum falls to 1847203/61068000. The decision log incorrectly attributes the failure to the slab optimum. With a sixth added-water line at target zero and τ = 1/10000, the correct shifted row 2 RHS is 1/10000. The unshifted RHS is zero and would miss possible water entry.

**Acceptance** — Append a Case B correction and reconcile the spec and handoff with the intentional implementation decision to shift rows 2–9. Preserve the current shift and both regression witnesses. The five-stream benchmark has zero row 2 shift.

## P6-07 · Medium · CSV identifiers can change during Lean serialization

**Evidence** — `python/solve_and_emit.py:1985-1994,2021-2023,2188-2190,2233-2235`, `DairyStandardization.lean:378-384`, `Phase6Regressions.lean:53-65`, Attack:110-114.

The replay appends a copy of raw milk with the distinct literal CSV identifier `raw\x5fmilk`. Python accepts both names. The emitter interpolates the name directly between Lean quotes. Lean decodes that escape to an underscore, so the names coincide. Identical metadata then passes split consistency. Attack checks the exact literal and a five-slot split. The replay exercises the loader and serializer directly, without claiming that the six-line CSV passes the full five-stream pipeline.

**Impact** — Two external identifiers can collapse to one inside the checked data. This loses traceability even when the numerical LP is unchanged.

**Acceptance** — Require lossless string round trips or reject unsupported identifiers at ingestion. Regress the literal backslash pair, quotes and whitespace normalization. Verify that distinct accepted identifiers remain distinct after Lean parsing.

## Verification and negative controls

`lake build` completed 44 jobs. The standalone attack compiled cleanly. Attack:93-108 checks an equality plane touching one upper corner, signed support attainment, complementary total-solids bounds, nominal certificate substitution, epsilon, malformed rays, invalid weights and a half-kilogram sheet. The designated grid rejected the latter. The exact vertex replay below matched both extrema on 500 seeded instances. These finite tests do not establish universal attainment.

Run from the repository root via `python -B -` on stdin. No emitter output or temporary CSV is written. The mutable-list test restores the original values in a finally block.

```python
import sys
sys.path.insert(0,'python')
import solve_and_emit as s
from fractions import Fraction as F
from pathlib import Path
from dataclasses import replace
from unittest.mock import patch
from io import StringIO
p=Path('data/dairy_streams.csv')
S=s.load_dairy_streams(p)
L=s.DEFAULT_DAIRY_LIMITS
T=s.DEFAULT_DAIRY_TAUS
B=s.SILO_SHEET
D=s.check_designated_dairy_batch
def fail(b,ss=S,ts=T):
 return s.dairy_batch_failures(L,ss,b,ts)

assert D(L,S,B)
P=[S[i] for i in (0,1,4,3,2)]
for b in ([9206,747,19,18,10],[9280,667,13,40,0]):
    assert fail(b)==[5] and D(L,P,[b[i] for i in (0,1,4,3,2)])
assert D(L,S[:4]+[S[1]],[9387,482,5,26,100])
risky=[9386,583,5,26,0]
assert fail(risky)==[5,8]
assert D(replace(L,min_fat=F('.032'),min_ts=F('.119')),S,risky)
wet=[9387,562,5,36,10]
assert fail(wet,S[:4]+[s.ADDED_WATER])==[2]
for role in ('addedWater','nfdm'):
    w=replace(s.ADDED_WATER,role=role)
    assert s.dairy_line_valid(w) and D(L,S[:4]+[w],wet)
saved=T.copy()
try:
    T[:]=[F(0)]*5
    assert D(L,S,risky)
finally:
    T[:]=saved
assert not D(L,S,risky)
def read(data):
    with patch.object(Path,'open',lambda *a,**k:StringIO(data)):
        return s.load_dairy_streams(p)
data=p.read_text(encoding='utf-8')
u='0.037'+'0'*27+'1'
x=read(data.replace('0.0370',u,1))[0]
assert sum(x.nominal)==1+F(1,10**31)
assert not s.dairy_line_valid(s.nominal_dairy(x))
z=data.replace('0.0370,0.0345,0.0395',','.join([u]*3),1)
z=z.replace('0.0840,0.0890','0.0865,0.0865').replace('0.8745,0.8785','0.8765,0.8765')
assert not s.dairy_line_valid(read(z)[0])
assert D(L,S,[9387,582,5,25,1])
assert fail([9387,582,5,25,1],S,T[:4]+[F(1,10000)])==[5,6,8]
assert fail(B,S,[T[0],T[1],F('0.0002002'),T[3],T[4]])==[5]
assert s.build_dairy_scale_lp(L,S+[s.ADDED_WATER],T+[F(1,10000)]).b[2]==F(1,10000)
alias=data.splitlines()[1].replace('raw_milk,',r'raw\x5fmilk,',1)
a=read(data.rstrip()+'\n'+alias+'\n')[-1]
assert a.name!=S[0].name and r'"raw\x5fmilk"' in s.lean_dairy(a)
print('All seven audit replays reproduced')
from itertools import product
import random
rng=random.Random(613)
for n in range(500):
 x,y=sorted(rng.sample(range(101),2))
 c=[x,y-x,100-y]
 lo=[F(rng.randint(0,v),100) for v in c]
 hi=[F(rng.randint(v,100),100) for v in c]
 k=[F(rng.randint(-8,8),3) for _ in c]
 vals=[]
 for j in range(3):
  for z in product(*zip(lo,hi)):
   v=list(z)
   v[j]+=1-sum(v)
   if lo[j]<=v[j]<=hi[j]: vals.append(sum(a*b for a,b in zip(v,k)))
 assert max(vals)==s.slab_upper_vec(k,lo,hi,1,1)
 assert min(vals)==-s.slab_upper_vec([-a for a in k],lo,hi,1,1)
print("500 vertex comparisons passed")
```
