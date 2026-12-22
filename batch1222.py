"""Low-I/O Lean run with explicit name resolution under wider imports.
Concatenate declarations in dependency order, with one section per original
file. The separate module-layout check is available in check1222.py.
"""
import re,os,sys,subprocess as sp,hashlib,json,time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
OUT=ROOT/'.lake/batches1222'
OUT.mkdir(exist_ok=True,parents=True)
LOG=ROOT/'.lake/verification'
LOG.mkdir(exist_ok=True,parents=True)
os.environ['LEAN_PATH']=str(OUT)+os.pathsep+os.environ.get('LEAN_PATH','')
os.environ.setdefault('LEAN_NUM_THREADS','1')
imports=re.compile(r'^import (\S+)[ \t]*$',re.M)
done={}
def visit(name):
    if name in done or name.startswith(('Lean.','Mathlib.')) or name=='Std': return
    t=Path(*name.split('.')).with_suffix('.lean').read_text(encoding='utf-8')
    for imp in imports.findall(t): visit(imp)
    done[name]=t

def scopes(t):
    return (sum(len(x.split('.')) for x in re.findall(r'^namespace (\S+)',t,re.M))
          +len(re.findall(r'^(?:noncomputable )?section\b',t,re.M))
          -sum(len(x.split('.')) for x in re.findall(r'^end(?: +([^\n ]+))? *$',t,re.M)))

def generate(name,mods,prev):
    lines=['import '+m for m in sorted(set(prev))]
    body=[]
    for n in mods:
        t=done[n]
        for dep in imports.findall(t):
            if dep not in done and 'import '+dep not in lines: lines.append('import '+dep)
        k=scopes(t)
        assert k in (0,1),(k,n)
        text=imports.sub('',t)
        # The broader batch also imports Mix.Z. Qualify the Gaussian
        # normalizer as it resolves under the original imports.
        if n in {'StableHeat.Gap.Scale','StableHeat.Gap.Interior',
                 'StableHeat.Gap.Family','StableHeat.Gap.Projection'}:
            text=re.sub(r'(?<![.\w])Z\b','Form.Z',text)
        if n=='StableHeat.Statement.Absorption':
            text=text.replace('diffuseMeasure,kernel_eq,convolution]', 'diffuseMeasure,kernel_eq,StableHeat.Heat.convolution]')
        if n in {'checks.'+x for x in ('BaseModeInDomain','DensityDerivatives','EigenFlux',
                    'FiniteTrialEnergy','GaussianGraphInclusion','GaussianInitial','JoinCharges',
                    'JoinedDerivative','WeightedDeficit')}:
            text=re.sub(r'(?<![.\w])weight_deriv\b','StableHeat.weight_deriv',text)
        if n=='checks.UniformProfileSlopes':
            text=text.replace('= potential a |x|','= Shooting.potential a |x|')
        if n.startswith('checks.') and 'priced q T' in text:
            text=re.sub(r'(?<![.\w])priced\b','StableHeat.Physical.priced',text)
        if n=='checks.LaplaceInitialBound':
            text=text.replace('ha ht,curvature,gradient_follow','ha ht,StableHeat.Smoothing.curvature,gradient_follow')
        if n=='checks.BandPushforward':
            text=text.replace('open Selection.Randomized (uniform)','')
            text=re.sub(r'(?<![.\w])uniform\b','StableHeat.Selection.Randomized.uniform',text)
        if n=='checks.CompensatorIntegral':
            text=text.replace('let A := total h x f g','let A := Remainders.total h x f g')
            text=text.replace('let D := diff h x f g','let D := Remainders.diff h x f g')
        if n=='checks.FirstAboveBudget':
            text=text.replace('(panel u w)','(StableHeat.Joint.panel u w)')
        if n=='checks.InitialScoreBound':
            text=text.replace('(local_budget q T','(StableHeat.Physical.local_budget q T')
        assert not re.search('^import ',text,re.M)
        body.extend(['-- File '+n, 'section',text,'end\n'*k+'end'])
    return '\n'.join(lines+body)+'\n'

def check(name,mods,prev,*,source=None,external=None,only_plan=False):
    content=generate(name,mods,prev)
    if source is not None: content=source
    if only_plan: return
    path=OUT/(name+'.lean')
    o=path.with_suffix('.olean')
    doc=path.with_suffix('.json')
    d=hashlib.sha256(content.encode())
    for n in sorted(set(prev)):d.update((OUT/(n+'.json')).read_bytes())
    for dep in external or []: d.update(dep.read_bytes())
    key=d.hexdigest()
    if o.exists() and doc.exists() and json.loads(doc.read_text())['key']==key and path.read_text(encoding='utf8')==content and hashlib.sha256(o.read_bytes()).hexdigest()==json.loads(doc.read_text())['olean_sha256']:
        print(name,'unchanged',flush=True)
        return
    path.write_text(content,encoding='utf8',newline='\n')
    start=time.time()
    print(time.ctime(),name,'checking',len(mods),'modules',flush=True)
    dest=LOG/(name+'.txt')
    with dest.open('wb') as log:
        rc=sp.call(['lean','-s65536','-DmaxHeartbeats=1200000','-DwarningAsError=true','-o',o.name,path.name],
                   cwd=OUT,stdout=log,stderr=sp.STDOUT)
    out=dest.read_text(encoding='utf8',errors='replace')
    if rc or not o.exists() or any("sorryAx" in line for line in out.splitlines() if "depends on axioms" in line):
        failure=re.search(r'^.*?\berror(?:\(|:)',out,re.M)
        start_at=failure.start() if failure else 0
        sys.exit(f'{name} failed with code {rc}\n'+out[start_at:start_at+2500])
    doc.write_text(json.dumps(dict(key=key,modules=mods,elapsed=round(time.time()-start,2),
        source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        olean_sha256=hashlib.sha256(o.read_bytes()).hexdigest()),indent=2))
    print(time.ctime(),name,'PASS',round(time.time()-start,2),'seconds',flush=True)

if __name__=='__main__':
    visit('EndpointOdd1222')
    base=[n for n in done if n.startswith('StableHeat.')]
    check('ProfileBase1222',base,[])
    check('EndpointProof1222',[n for n in done if n not in base],['ProfileBase1222'])
