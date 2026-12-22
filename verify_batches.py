"""Run the stable_1222 checks with fewer Lean startups on a low-memory machine.

Use 'lake env python verify_batches.py' after fetching the cache and running
'python check1222.py --kernel --jobs 1'. No modification of GitHub source files.
The 52 original arithmetic modules keep their file boundaries. Other modules
are grouped by dependency order. The original audit module-count test is only
applicable to the ordinary build, which is available with check1222.py.
"""
import hashlib, json, os, re, subprocess as sp, sys, time
from pathlib import Path
import batch1222 as b
from check1222 import ALLOWED, ADDED, check_sources, manuscript
plan='--plan' in sys.argv
env_stages=sys.argv[1:]
kernel=b.ROOT/'.lake/kernel1222'
os.environ['LEAN_PATH']=str(kernel)+os.pathsep+os.environ['LEAN_PATH']
order={}
orig_kernel='StableHeat.Cert.Kernel'
b.visit(orig_kernel)
arith=set(b.done)
if len(arith)!=52: raise SystemExit("Unexpected kernel input inventory")
for n in arith: order[n]=orig_kernel
external=[kernel/Path(*n.split('.')).with_suffix('.olean') for n in sorted(arith)]
if not plan:
    if not all(p.is_file() for p in external): raise SystemExit('Missing kernel computation modules')
    if not (b.LOG/'KernelAudit1222.txt').is_file(): raise SystemExit('Run the numerical check first')
    if 'version 4.37.0,' not in sp.check_output(['lean','--version'],text=True):
        raise SystemExit("Wrong toolchain")
    check_sources(manuscript())

def group(label,ms):
    if not ms: return
    # Preserve the original import context for the two functions named energy.
    if 'StableHeat.Prefix' in ms and len(ms)>1:
        group('Prefix1222',['StableHeat.Prefix'])
        ms=[m for m in ms if m!='StableHeat.Prefix']
    prev=set()
    for n in ms:
        if n in order:raise SystemExit('Repeated input: '+n)
        for dep in b.imports.findall(b.done[n]):
            if dep not in b.done:continue
            if dep not in order:raise SystemExit(f'Missing prerequisite {dep} of {n}')
            if order[dep]!=label:prev.add(order[dep])
        order[n]=label
    if plan: print(label,len(ms),sum(len(b.done[n].splitlines()) for n in ms))
    text=b.generate(label,ms,prev)
    b.check(label,ms,prev-{orig_kernel},source=text,external=external if orig_kernel in prev else None,only_plan=plan)
    if not plan:
        expected=[k for m in ms for k in re.findall(r'^#print axioms (\S+)',b.done[m],re.M)]
        if expected:
            s=(b.LOG/(label+'.txt')).read_text(encoding='utf8')
            actual=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
            if sorted(k for k,_ in actual)!=sorted(expected):
                raise SystemExit(f'{label}: mismatched axiom report names, expected {len(expected)}, got {len(actual)}')
            for k,ax in actual:
                if {v.strip() for v in ax.split(',') if v.strip()}-ALLOWED:
                    raise SystemExit('Unexpected dependency '+k+' '+ax)
            print(label,len(actual),'axiom reports checked',flush=True)

def phase(name,targets,limit=6200):
    for t in targets:b.visit(t)
    ms=[n for n in b.done if n not in order]
    if name.endswith('Local'):
        ms=list(targets)
    # The standalone manuscript specification introduces names shadowing
    # SPDE.heat, Jump.cost and Form.cost. Preserve its original visibility.
    if name in ('TestBase1222','StepBase1222','PreviousStepBase1222','Additional1222'):
        spec={'checks.Specification'}
        for n,t in b.done.items():
            if spec.intersection(b.imports.findall(t)):spec.add(n)
        phase(name+'Local',[n for n in ms if n not in spec],limit)
        ms=[n for n in ms if n in spec]
    j=0
    while ms:
        n=0
        while n<len(ms) and (n==0 or sum(b.done[x].count('\n') for x in ms[:n+1])<=limit):
            n+=1
        j+=1
        group(name if j==1 and n==len(ms) else f'{name}B{j:02}',ms[:n])
        ms=ms[n:]

def replay(label):
    if plan:return
    fn=b.LOG/(label+'-replay.txt')
    record=b.OUT/(label+'-replay.sha256')
    digest=hashlib.sha256((b.OUT/(label+'.json')).read_bytes()).hexdigest()
    if record.exists() and fn.exists() and record.read_text()==digest and ('replaying '+label) in fn.read_text(encoding='utf8'):
        print(label,'replay unchanged',flush=True)
        return
    proc=sp.run(['leanchecker','-v',label],cwd=b.OUT,stdout=fn.open('wb'),stderr=sp.STDOUT)
    if proc.returncode or ('replaying '+label) not in fn.read_text(encoding='utf8'): raise SystemExit('Replay failed: '+label)
    record.write_text(digest)
    print(label,'replayed',flush=True)

b.visit('EndpointOdd1222')
group('ProfileBase1222',[n for n in b.done if n not in order and n.startswith('StableHeat.')])
group('EndpointProof1222',[n for n in b.done if n not in order])
phase('SpectralBase1222',['StableHeat.Spectral','StableHeat.Cert.Sound','StableHeat.Statement.Variational'])
phase('CriticalBase1222',['StableHeat.Critical'])
phase('Analytic1222',['Analytic1222'])
replay('Analytic1222')
if '--analytic' in env_stages: sys.exit(0)
phase('MainBase1222',['StableHeat.Statement.Main'])
phase('Core1222',['StableHeat'])
phase('Spec1222',['checks.Specification'])
phase('Contract1222',['checks.Contract'])
phase('ExponentDefs1222',['checks.SpectralStatement'])
phase('Stable1222Limit',['Stable1222Limit'])
phase('TestBase1222',['checks.SmoothTests','checks.CountableJumps','checks.MarginalProof','checks.CostDilation','checks.MaximalClause','checks.PropositionByCompactness'])
phase('RevisedConsistency',['RevisedConsistency'])
replay('RevisedConsistency')
phase('StepBase1222',['checks.SameDataUpper','checks.VanishingReplacements'])
phase('Stable1222Step',['Stable1222Step'])
phase('AnalyticTable1222',['AnalyticTable1222'])
phase('Stable1222',['Stable1222'])
replay('Stable1222')
phase('Gaussian1222',['Gaussian1222'])
phase('ComparisonBase1222',['checks.ComparisonAtZero'])
phase('Weighted1222',['Weighted1222'])
print('Main declarations included',len(order),flush=True)
if '--main' in env_stages:sys.exit(0)
phase('PreviousStepBase1222',['checks.SameDataLower'])
phase('AlphaStableStep3',['AlphaStableStep3'])
replay('AlphaStableStep3')
audit=(b.ROOT/'checks/Audit.lean').read_text(encoding='utf8')
supp=re.findall(r'^import (checks\.\w+)$',audit,re.M)
phase('Additional1222',supp)
phase('Grid1222',['Grid1222'])
phase('StepUniform1222',['StepUniform1222'])
cores={n for n in order if n=='StableHeat' or n.startswith('StableHeat.')}
if len(cores)!=938 or set(supp)!={k for k in order if k.startswith('checks.')} or len(supp)!=2783:
    raise SystemExit("Incomplete module inventory")
for n in ('Statements','FormulaSignatures','Displays','Inline'):
    phase(n+'1222',['checks.'+n],limit=50000)
# The audit enumerates original *modules*. In this separate grouped run,
# classify the imported batches using their exact membership, count the
# distinct batches instead and keep all term and type tests unchanged.
core_groups={order[k] for k in cores}-{orig_kernel}
supp_groups={order[k] for k in supp}
assert not core_groups & supp_groups
before=set(core_groups)|set(supp_groups)
baseImports=sorted(before|{orig_kernel})
body='\n'.join('import '+x for x in baseImports)+'\n'+re.sub(r'^import checks\.\w+\n','',audit,flags=re.M)
def test_names(items):
    return '(#['+', '.join(chr(96)+name for name in sorted(items))+'] : Array Lean.Name).contains mod'
body=body.replace('('+chr(96)+'StableHeat).isPrefixOf mod','(('+chr(96)+'StableHeat.Cert).isPrefixOf mod || '+test_names(core_groups)+')')
body=body.replace('('+chr(96)+'checks).isPrefixOf mod','('+test_names(supp_groups)+')')
body=body.replace('modules == 938',f'modules == {len(core_groups)+52}')
body=body.replace('supplementary == 2783',f'supplementary == {len(supp_groups)}')
body=body.replace('Project modules audited','Project batches and arithmetic modules audited')
body=body.replace('Supplementary modules audited','Supplementary batches audited')
b.check('BatchAudit1222',[],before,source=body,external=external,only_plan=plan)
if not plan:
    out=(b.LOG/'BatchAudit1222.txt').read_text(encoding='utf8')
    for msg in ['AXIOM AUDIT PASSED','Proof types checked against independent targets = 94',
                'CORRECTION UNDER IDENTICAL HYPOTHESES PASSED','KERNEL DEPENDENCY GRAPH EXPORTED']:
        if msg not in out:raise SystemExit('Missing '+msg)
    print('Grouped Lean recheck passed, including the 94 independent targets.')
print('Original source modules:',len(cores),len(supp),'core groups:',len(core_groups),'supplement groups:',len(supp_groups))

# Independently audit all 1222 declarations, including private and generated
# constants, using the same term walk as the upstream core audit.
new_groups={order[n] for n in ADDED+['RevisedConsistency','AlphaStableStep3']}
for label in sorted(new_groups):
    replay(label)
walk=audit[audit.index('import Lean.Util.CollectAxioms'):].split('set_option maxHeartbeats 64000000 in')
new_audit='\n'.join('import '+name for name in sorted(new_groups))+'\n'+walk[0]+\
    'set_option maxHeartbeats 64000000 in'+walk[1]+'\nend Audit\n'
new_audit=new_audit.replace('('+chr(96)+'StableHeat).isPrefixOf mod','('+test_names(new_groups)+')')
new_audit=new_audit.replace(chr(96)+'StableHeat.Statement.main',chr(96)+'Manuscript.Stable1222.theorem12_and_remark13')
new_audit=new_audit.replace(chr(96)+'StableHeat.HalfLine.main',chr(96)+'Manuscript.Stable1222.proposition214')
new_audit=new_audit.replace('modules == 938',f'modules == {len(new_groups)}')
new_audit=new_audit.replace('Project modules audited','Revision batches audited')
b.check('RevisionAudit1222',[],new_groups,source=new_audit,only_plan=plan)
if not plan:
    if 'Unexpected axioms including sorryAx = 0' not in (b.LOG/'RevisionAudit1222.txt').read_text(encoding='utf8'):
        raise SystemExit('Missing revision audit confirmation')
    print('Revision audit passed.',flush=True)
