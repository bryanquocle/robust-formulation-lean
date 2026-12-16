# Whole-package review for v0.9.0

Target `d4206014054163271e06cbf47fd2b36278d5dd17` on local main, 2026-12-16. Audit only. Preserve this revision for reproductions.

**Recommendation — hold release for WR-01, 02, 05 and 07.** The frozen schedule accepts a causal cycle. The Python LP mirror accepts conflicting certificates on untyped inputs. Two emitters can change what the resulting proof refers to. I found no false Lean implication or nonstandard axiom in the declarations checked. A green kernel check still establishes only the proposition that was generated.

## Baseline and scope

From the repository root with Anaconda on PATH, before adding audit sources, all of the following passed.

| Command or test | Observation |
|---|---|
| `lake build` | 68 jobs, no warnings |
| `lake env lean RobustFormulation/AxiomAudit.lean` | 1,246 distinct targets, standard axioms only. See WR-10 for independent coverage. |
| `python -m unittest python/test_solve_and_emit.py` | 172 passed, zero skips |
| `python -m unittest python/test_allergen_verify.py` | 62 passed, zero skips |
| Regeneration in those suites | 8/8 byte-identical, seven via python/test_solve_and_emit.py:2286 and one via python/test_allergen_verify.py:265 |
| `lake env lean audits/v0.9-whole-repo/WholeRepoAttack.lean` | Exit 0 without diagnostics on the baseline imports |

Source inventory under RobustFormulation found 173 check definitions, 50 evaluate definitions and 192 theorem names ending in `_sound` using the patterns below. Reviewed guard placement and conclusions by family, with targeted executions. This is a source review and finite test set, not an exhaustive proof of all Python/Lean input equivalences. The build uses lakefile.toml and RobustFormulation.lean.

| Family | Boundary reviewed |
|---|---|
| Types, Certificates, Checker, SlabCore | Dimension, signs, interval nonemptiness, exact objectives and zip lengths. Checker.lean:182–191,225–231 and SlabCore.lean:91–111,155. The empty feasible LP passes, its negative epsilon and empty Farkas ray fail. A dimension-zero slab needs a sum interval containing zero. The singleton signed bound is exact. |
| v1–4 | Endpoint, nominal realization, LP binding, coupled and frozen verdicts. No new contradiction in exact Lean certificates. Excluded the previously documented v1 Farkas input-length issue. |
| 5–7 | Slab, nominal and designated checks, scale tolerances, batch rows and frozen sheets. Distinguish diagnostics from whole-sheet decisions below. |
| 8–8.1 | Depot, operational, designated and frozen restrictions, caps, length and closed-bin guards. No new frozen bypass reproduced. |
| 9 | Separate allergen verdict domain, graph validation, cleaning, label, plant and catalog membership. No inference of optimization infeasibility from a missing schedule. |

References below use G = RobustFormulation/AllergenGraph.lean, W = RobustFormulation/Phase9Witnesses.lean, S = python/solve_and_emit.py and P = python/allergen_verify.py. Each WR number in the companion Lean file identifies a witness or exact control. The single replay below exercises the Python, generated-module and CI cases in report order by group.

## Findings

### WR-01 · High · Phase 9 frozen wrapper · model soundness

G:794–798,816–827,1644–1661, W:100–103, P:548–555,667–672. Both implementations verify three SKU0 runs. Line A requires run 0 before 2. Run 0 uses run 1 from B and 1 uses 2 from A. Ranks decrease along parent links, yet the combined order requires 0 < 2 < 1 < 0. The Lean witness also proves the order impossible. This defeats same-line causality through an indirect ancestor without needing physical timestamps, beyond the clock exclusion in audits/phase-9/Phase9-Gemini-Adjudication.md:81–96. A planner cannot execute this rework trace.

**Accept when** both mirrors reject cycles in the union of line-successor and parent-to-child edges as invalid at every tier. Keep feasible interleavings and unrelated cross-line runs valid.

### WR-02 · High · Shared Phases 1–8.1 Python · Lean/Python parity

S:335–340,368–377,426–435,594–599. For A = [[1.0],[-1.0]], b = [1,-1], c = [0], x = 1 is feasible and optimal. The ray [1 + 10⁻²⁰,1] also passes. Mixed arithmetic rounds the positive transpose product to zero while the exact dot product stays positive. The integer matrix and Lean reject the ray. Separately A = [], b = [1], c = [0] accepts x = y = [0] because zip drops the constraint. This affects direct Python calls outside the annotated exact domain. No canonical Lean infeasibility proof was invalidated.

**Accept when** both predicates require exactly m rows of n entries, reject malformed records, bools and nonfinite inputs, and either reject floats or normalize once before all arithmetic. Test both witnesses, including NaN and missing attributes, with a consistent validation error or false.

### WR-03 · Medium · Phases 6–7 Python · Lean/Python parity

S:2195–2228,2253–2257,3195–3226,3250–3254. Passing an iterator of the same all-first-bin masses changes dairy failures [6] and CPG failures [4,5,6,7,9,10,11,13,14] to [] because validation consumes the values before zip. Conversely frozen stream iterators reject passing sheets. A downstream user relying on the row report gets a false all-clear. This demonstration does not show a failing batch passing the entire frozen checker.

**Accept when** one snapshot feeds validation and computation, or unsupported iterators fail explicitly before consumption. Match diagnostics and decisions for list, tuple and generator inputs, including tolerances.

### WR-04 · Medium · Infrastructure · CLI/emitter integrity

S:5917–5929,5947–5949. A valid base input with NaN in the dairy CSV exits 1 after replacing the base file and leaving the old dairy output. The pair now describes two generations. Single bad base and blank SKU controls preserve the original files. The base-only validation switch exits 0 on the dairy case and cannot serve as multi-output preflight.

**Accept when** all requested inputs and outputs are checked before publication. Reject duplicate destinations, stage all files, preserve existing bytes on later failures and test failure at each output position.

### WR-05 · High · Phase 6 custom output · CLI/emitter integrity

S:2000–2028,2337–2362,2371. A valid name `sample_@@silo_float@@` becomes `sample_0.468536` after repeated template substitution. The module compiles and credits data/dairy_streams.csv. The resulting proof refers to a different identifier and has misleading provenance. Canonical regeneration is unaffected.

**Accept when** template expansion never reinterprets inserted values, the parsed name equals the emitted Lean string, and changed inputs have an unambiguous custom banner. Test literal marker text across emitters.

### WR-06 · Medium · Phase 9 custom output · CLI/emitter integrity

P:225–242,1437–1440,1463–1467. The accepted name `trial/-lot` reaches a documentation comment verbatim. The CLI succeeds and writes a module that Lean rejects with an unterminated comment. String escaping alone does not protect comment syntax. No claim of code execution.

**Accept when** arbitrary CSV text is absent from generated comments or safely encoded there. Preserve names as data and require compilable output or a validation failure with unchanged destination.

### WR-07 · High · Phase 9 Tier 3 · Lean/Python parity

P:827–832,1033–1042,1187–1193,1428–1444 and W:94–103. Rename milk_whey_bar to renamed. Python correctly marks custom B1 invalid at Tier 3. Despite a correct CUSTOM CSV banner, the generated module binds skus7 to its own rows. Appending a kernel assertion proves its frozen evaluator returns verified on that same B1. The companion file compares local and canonical membership directly. The checked-in canonical wrapper still rejects the rename.

**Accept when** generated Tier 3 compares to an independent canonical constant or omits the frozen claim entirely on custom output. Test the generated evaluator itself, including modified used and unused catalog rows under the stated per-run contract.

### WR-08 · Medium · Phase 9 planner · Lean/Python parity

P:596–632,887–921. A single oats SKU with possible supplier sesame and no direct allergens has a verified zero-wash plan with sesame PAL. The optimizer reports None because the greedy constructor supplies no PAL. Order enumeration cannot recover that missing declaration. This is a search completeness defect.

**Accept when** candidates include required unresolved advisory declarations from current state, supplier and rework, excluding effective direct allergens. Return a checked zero-wash plan here and distinguish search failure from proven infeasibility.

### WR-09 · Medium · Phase 9 frozen wrapper · label policy gap

G:572–590,647–658, W:100–103, P:609–632. SKU0 on Line_B with both label and PAL listing milk verifies. Effective direct is empty. Disjointness uses effective direct rather than the actual declared label, so the existing direct-overlap regression misses this case. Both fields communicate milk without modeled support. This is an internal label-consistency issue, not a statutory determination.

**Accept when** declared and advisory lists cannot overlap in a verified run. Decide explicitly whether extra direct declarations require evidence. Retain the existing effective-direct overlap controls.

### WR-10 · Medium · Infrastructure · CI/audit gap

.github/workflows/ci.yml:47–59 and RobustFormulation/AxiomAudit.lean (missing entries itemized by source line below). The count check passes with 1,246 unique targets against 1,330 public source theorems. The additional 84 checked separately through Lean stdin use only standard axioms. A dependency may already be transitively inspected, but these names lack individual coverage. A fixed count and denylist cannot enforce set equality or prevent an unexpected axiom under a new name.

**Accept when** CI compares fully qualified public declarations with unique targets, detects missing, duplicate and stale names, and checks actual axiom sets against the approved allowlist. Test one omission plus one duplicate at constant count.

Under RobustFormulation/, each number is a source line and each name has prefix `RobustFormulation.` omitted.

- **BoxRobust.lean** `30 mul_le_worstCaseUpper`, `39 worstCaseLower_le_mul`, `81 LinCoeff.eval_le_upper`, `90 LinCoeff.lower_le_eval`, `137 realSum_le_upperSum`, `151 lowerSum_le_realSum`, `166 realSum_lin`, `203 realSum_branch1`, `208 realSum_protein_split`, `215 realSum_branch2`, `262 AffineUpper.at`, `271 AffineLower.at`, `305 div_le_of_le_mul`, `312 le_div_of_mul_le`

- **Certificates.lean** `30 dot_comm`, `35 dot_add_left`, `41 dot_smul_left`, `48 dot_le_dot`, `58 dot_nonneg`, `69 dot_congr_right`, `77 dot_zero_left`, `83 dot_mulVec`

- **Checker.lean** `88 checkValid_yieldGuard`, `93 checkValid_weights`, `109 affineUpperB_sound`, `114 affineLowerB_sound`, `136 checkRobust_endpoints`, `173 allBelow_sound`

- **CoupledSimplex.lean** `51 checkCoupledValid_yieldGuard`, `57 checkCoupledValid_weights`, `101 LinCoeff.eval_eq_mass_add_subOne`, `138 coupledUpperSum_le_upperSum`, `149 coupledUpperSum_eq_linSum`, `179 AffineUpper.mono`, `271 checkCoupledRobust_endpoints`, `355 evaluateCoupled_ne_infeasible`, `399 coupledEndpoints_of_rows`, `420 coupledRows_of_endpoints`, `443 mulVec_buildCoupledRobustLP`, `583 checkInBox_sound`

- **Phase4Witnesses.lean** `25 Phase4Witnesses.coupledA_robust_optimal`, `27 Phase4Witnesses.coupledA_nominal_optimal`, `61 Phase4Witnesses.coupledA_optimum`, `87 Phase4Witnesses.separation_v1_valid`, `95 Phase4Witnesses.coupledBlend_compliant`, `104 Phase4Witnesses.corner_realizes`, `124 Phase4Witnesses.coupledC_widened_nonempty`, `130 Phase4Witnesses.coupledC_ray_checks`, `150 Phase4Witnesses.coupledTamper_differs`, `152 Phase4Witnesses.coupledTamper_checks_on_tampered_matrix`

- **RobustLP.lean** `33 linSum_add`, `39 linSum_neg`, `45 linSum_smul`, `54 roleSum_eq_linSum`, `63 weightSum_eq_linSum`, `68 upperSum_eq_linSum`, `74 lowerSum_eq_linSum`, `80 dot_cons`, `86 linSum_blendOf`, `96 weightsNonneg_blendOf`, `108 nonneg_of_weightsNonneg_blendOf`, `162 endpoints_of_rows`, `183 rows_of_endpoints`, `237 mulVec_buildRobustLP`, `275 checkPrimalDual_primalObj`, `335 checkRealizes_blendOf`, `390 evaluate_ne_infeasible`

- **Witnesses.lean** `41 Witnesses.caseA_nominal_optimal`, `46 Witnesses.caseA_verified`, `71 Witnesses.caseA_epsilon_zero`, `84 Witnesses.caseB_robust_fails`, `90 Witnesses.caseB_lot_in_box`, `92 Witnesses.caseB_yield_in_range`, `148 Witnesses.caseC_ray_checks`, `156 Witnesses.caseC_verdict`, `170 Witnesses.caseD_meatless`, `172 Witnesses.caseD_valid_input`, `174 Witnesses.caseD_meat_floor`, `176 Witnesses.caseD_spi_cap`, `179 Witnesses.caseD_added_water`, `184 Witnesses.caseD_not_infeasible`, `196 Witnesses.tamper_differs`, `198 Witnesses.tamper_checks_on_tampered_matrix`, `203 Witnesses.tamper_blend_not_robust`

### WR-11 · Medium · Infrastructure · CI/audit gap

.github/workflows/ci.yml:38–45,61–79. The grep skips whole line comments but flags block comments, string literals and inline comments. Its glob covers the root library file and immediate module files only. The replay step omits phases 2, 4 and 9. Local exit statuses were 1 for 2, 4, 6 and 9 and 0 for 5, 7, 8 and 8.1. Historical negative tests can fail by design. Phase 6 only counts seven location-prefixed lines, so diagnostic identity is unchecked. Both Python suites and all eight identity checks do run.

**Accept when** scan scope follows the production module tree and distinguishes syntax from comments and strings. Inventory historical files with explicit expected outcomes or retirement reasons. Match negative cases by named invariant and intended failure, rejecting unrelated errors.

### WR-12 · Medium · Phase 9 · documentation/regulatory overclaim

W:354 and its template P:1389 still say “safe under 21 CFR § 117.135” despite W:12–20 and SPEC.md:359. The B7 witness checks modeled schedule predicates with assumed wash evidence. [21 CFR 117.135(c)(2)–(3)](https://www.ecfr.gov/current/title-21/section-117.135) covers actual allergen and sanitation controls. The computation cannot establish facility implementation. See also [FDA allergen guidance, Edition 5, D.13–15](https://www.fda.gov/media/117410/download#page=22) for voluntary advisory labeling. README.md:69,79 already qualifies scope. No separate new claim identified in REPRODUCIBILITY.md.

**Accept when** the template and regenerated B7 say “passes the modeled schedule checks under the stated wash assumptions” and retain the dedicated-history failure. Test the exact output sentence.

### WR-13 · Medium · Phase 5 Python · Lean/Python parity

S:1471,1564–1597,1602–1603,1650–1652 and RobustFormulation/OperationalMargins.lean:93–95. Moving 0.1 kg from beef to water in batch1 fails at the default scale. An in-process alias replacing the contents of DEFAULT_TAUS with zeros makes the unchanged default call pass. Lean confirms it requires changed assumptions. This is shared process state, not a CSV-only change or a property of the frozen Lean constant.

**Accept when** default tolerances and benchmark sheets are immutable and working copies cannot change subsequent default calls. Keep explicitly supplied alternative scales separate.

## Executable reproduction

Run in PowerShell from the baseline root after the build, with these audit files present. The launcher reads the Python block in this document. Temporary custom outputs stay outside the checkout. Assertions describe baseline behavior. Red diagnostic exits from historical or intentionally malformed cases are expected. The mutable-default probe restores the original values in its isolated interpreter.

```powershell
$a = 'C:\Users\bryan\anaconda3'
$env:Path = "$a;$a\Library\bin;$a\Library\mingw-w64\bin;$env:Path"
$env:PYTHONIOENCODING = 'utf-8'
$env:PYTHONDONTWRITEBYTECODE = '1'
$md = Get-Content -Raw -Encoding utf8 audits/v0.9-whole-repo/WholeRepo-Handoff.md
$code = [regex]::Match($md,'(?ms)^```python\r?\n(.*?)^```').Groups[1].Value
if (!$code) { throw 'Missing replay' }
$code | & "$a\python.exe" -B -
if ($LASTEXITCODE) { throw 'Replay failed' }
```

```python
import sys,re
from pathlib import Path
sys.path.insert(0,'python')
# WR-01 to 03, 08 and 09
import solve_and_emit as s, allergen_verify as v
from fractions import Fraction as Q
from decimal import Decimal
a=v.FROZEN_ALLERGEN_SKUS[0]
def run(i,line,pos,**kw):return v.make_run(i,'Line_'+line,pos,a,**kw)
back=[run(0,'A',0,parents=(1,),rank=2),run(1,'B',0,parents=(2,),rank=1),run(2,'A',1)]
assert v.evaluate_frozen_allergen_schedule(back)=='verified'
x=Q(1)+Q(1,10**20)
lp=s.LP([[1.],[-1.]],[1,-1],[0])
assert s.check_farkas_ineq(lp,[x,1]) and s.check_primal_dual(lp,s.Certificate([1],[0,0],0))
assert not s.check_farkas_ineq(s.LP([[1],[-1]],[1,-1],[0]),[x,1])
assert s.check_primal_dual(s.LP([], [1],[0]),s.Certificate([0],[0],0))
for f,L,S,M,ff in [(s.dairy_batch_failures,s.DEFAULT_DAIRY_LIMITS,s.FROZEN_DAIRY_STREAMS,s.SILO_SHEET,s.check_frozen_dairy_silo_sheet),(s.cpg_batch_failures,s.DEFAULT_CPG_LIMITS,s.FROZEN_CPG_INGREDIENTS,s.CPG_BATCH_SHEET,s.check_frozen_cpg_batch_sheet)]:
 m=[sum(M)]+[0]*(len(M)-1)
 print(f(L,S,m),f(L,S,iter(m)),ff(S,M),ff(iter(S),M))
z=v.make_sku('cc','oats',(),supplier_cc=('sesame',))
print(v.optimal_single_line_schedule([z]),v.evaluate_designated_plant_schedule([v.make_run(0,'Line_A',0,z,pal=('sesame',))]))
print(v.evaluate_frozen_allergen_schedule([run(0,'B',0,label=('milk',),pal=('milk',))]))
def probe(fn):
 try:print(fn())
 except Exception as e:print(type(e).__name__)
for val in [True,Decimal('NaN'),1.0]:
 probe(lambda:s.check_primal_dual(s.LP([[1]],[1],[0]),s.Certificate([val],[0],0)))
 probe(lambda:run(val,'A',0))
probe(lambda:v.evaluate_schedule([object.__new__(v.Run)]))
probe(lambda:s.check_primal_dual(object.__new__(s.LP),s.Certificate([],[],0)))
print([(k,type(t).__name__) for k,t in vars(s).items() if k.isupper() and isinstance(t,(set,list,dict))])
# WR-13
I=s.load_slab_ingredients(Path('data/sausage_ingredients_p5.csv'))
L=s.DEFAULT_LIMITS
m=s.BATCH_5B1.copy()
probe(lambda:s.check_plant_batch(L,I,iter(m)))
old=s.DEFAULT_TAUS[:]
try:
 for i in range(1,20):
  m[0]-=Q(1,10)
  m[2]+=Q(1,10)
  if not s.check_plant_batch(L,I,m) and s.check_plant_batch(L,I,m,[0]*6):
   s.DEFAULT_TAUS[:]=[Q(0)]*6
   print(i,m,s.check_plant_batch(L,I,m))
   break
finally:s.DEFAULT_TAUS[:]=old
# WR-04 to 07
import subprocess,tempfile
def cli(mod,*args):
 r=subprocess.run([sys.executable,'-B','python/'+mod+'.py',*args],capture_output=True,text=True,encoding='utf8')
 print(mod,r.returncode,r.stderr.splitlines()[-1][:140] if r.stderr else 'ok')
 return r.returncode
def lean(p):
 r=subprocess.run(['lake','env','lean',str(p)],capture_output=True,text=True,encoding='utf8')
 print('Lean',r.returncode,r.stdout[:150])
 return r.returncode
with tempfile.TemporaryDirectory() as td:
 d=Path(td)
 x,y,z,u=[d/a for a in ('base.lean','dairy.lean','ag.lean','input.csv')]
 ag=Path('data/allergen_skus.csv').read_text(encoding='utf8')
 dairy=Path('data/dairy_streams.csv').read_text(encoding='utf8')
 meat=Path('data/sausage_ingredients.csv').read_text(encoding='utf8')
 def put(t):u.write_text(t,encoding='utf8')
 def phase9():return cli('allergen_verify','--csv',u,'--emit-phase9',z)
 def phase6(*flags):return cli('solve_and_emit','--emit',x,'--csv-dairy',u,'--emit-phase6',y,*flags)
 for p in x,y,z:p.write_bytes(b'old')
 put(ag.replace("milk_whey_bar"," ",1))
 assert phase9()!=0 and z.read_bytes()==b'old'
 put(meat.replace('6.20','NaN',1))
 assert cli('solve_and_emit','--csv',u,'--emit',x)!=0 and x.read_bytes()==b'old'
 put(dairy.replace('0.0370','NaN',1))
 assert phase6('--validate-csv')==0
 assert phase6()!=0 and x.read_bytes()!=b'old' and y.read_bytes()==b'old'
 put(dairy.replace("raw_milk,","sample_@@silo_float@@,",1))
 if phase6()==0:
  print(y.read_text(encoding='utf8').splitlines()[0])
  print(next(l[:90] for l in y.read_text(encoding='utf8').splitlines() if 'sample_' in l))
  lean(y)
 put(ag.replace('milk_whey_bar','renamed',1))
 if phase9()==0:
  print(z.read_text(encoding='utf8').splitlines()[0])
  assert v.evaluate_frozen_allergen_schedule(v.benchmarks(v.load_allergen_skus(u))["b1"])=="invalid"
  src=z.read_text(encoding='utf8')+"\nopen RobustFormulation.Phase9Witnesses\nexample : evaluateFrozenAllergenSchedule b1Runs = .verified := by decide +kernel\n"
  r=subprocess.run(['lake','env','lean','--stdin'],input=src,text=True,encoding='utf8',capture_output=True)
  print('custom frozen',r.returncode,r.stdout[:400])
  assert not r.returncode
 put(ag.replace('milk_whey_bar','trial/-lot',1))
 if phase9()==0:lean(z)

# WR-10 and 11
from collections import Counter
root=Path('RobustFormulation')
audit=re.findall(r'^#print axioms (\S+)',(root/'AxiomAudit.lean').read_text(encoding='utf8'),re.M)
pub={}
for f in sorted(root.rglob('*.lean')):
 lines=f.read_text(encoding='utf8').splitlines()
 ns=[]
 for i,l in enumerate(lines,1):
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end ') and ns:ns.pop()
  m=re.match(r'^(?:@\[[^]]+\]\s*)?(?:protected |public )?(?:theorem|lemma)\s+(\S+)',l)
  if m:pub['.'.join(ns+[m[1]])]=(f.name,i)
print(len(pub),len(audit),len(set(audit)))
import subprocess
diff=set(pub)-set(audit)
for name in sorted(set(pub[n][0] for n in diff)):
 print(name,', '.join(str(i)+' '+n.split('RobustFormulation.')[1] for n,(f,i) in pub.items() if n in diff and f==name))
z=subprocess.run(['lake','env','lean','--stdin'],input="import RobustFormulation\n"+''.join('#print axioms '+n+'\n' for n in sorted(diff)),text=True,capture_output=True,encoding='utf8')
print(z.returncode,z.stdout.count('depends on axioms:')+z.stdout.count('does not depend'),set(re.findall(r'axioms: \[([^]]*)',z.stdout)))
src='\n'.join(p.read_text(encoding='utf8') for p in root.rglob('*.lean'))
for pat in (r'(?:def|abbrev) (check\w+)',r'(?:def|abbrev) (evaluate\w+)',r'theorem (\w+_sound)\b'):
 print(pat,len(re.findall('^'+pat,src,re.M)))

ci=Path('.github/workflows/ci.yml').read_text(encoding='utf8')
pat=re.search(r"grep -rnE '([^']+)'",ci)[1]
for line in ['-- sorry','/- sorry -/','def exampleName := "sorry"','def ok := 1 -- sorry']:
 print(line,bool(re.search(pat,line) and not re.match(r'^\s*--',line)))
for p in sorted(Path('audits').glob('phase-*/*Attack.lean')):
 out=subprocess.run(['lake','env','lean',p.as_posix()],capture_output=True,text=True,encoding='utf8')
 print(p.name,'CI' if p.as_posix() in ci else 'omitted',out.returncode,
       sum('error:' in l for l in out.stdout.splitlines()))

# WR-12
for f in ['python/allergen_verify.py','RobustFormulation/Phase9Witnesses.lean']:
 print(f,[i for i,l in enumerate(Path(f).read_text(encoding='utf8').splitlines(),1)
          if 'safe under 21 CFR' in l])
```
