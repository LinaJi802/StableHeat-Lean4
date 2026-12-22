#!/usr/bin/env python3
"""Windows / POSIX recheck of the pinned Lean project and stable_1222 supplement.
Use python check1222.py --help. No network use in --source or --kernel mode.
"""
from __future__ import annotations
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parent
LOG = ROOT / '.lake' / 'verification'
OUT = ROOT / '.lake' / 'build' / 'lib' / 'lean'
FLAGS = ['-DwarningAsError=true', '-s65536']
SPECTRAL = ['EndpointProfile1222','EndpointUnique1222','EndpointSpectrum1222','EndpointOdd1222']
ADDED = ['AnalyticTable1222', *SPECTRAL, 'Analytic1222', 'Stable1222Limit', 'Stable1222Step',
         'Stable1222', 'Gaussian1222', 'StepUniform1222', 'Weighted1222', 'Grid1222']
ALLOWED = {'propext','Classical.choice','Quot.sound'}
def manuscript():
    return next((p for p in (ROOT/'manuscript'/'stable_1222.tex', ROOT.parent/'stable_1222.tex')
                 if p.is_file()), None)

os.chdir(ROOT)
LOG.mkdir(parents=True,exist_ok=True)
OUT.mkdir(parents=True,exist_ok=True)
os.environ['PYTHONUTF8']='1'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
os.environ.setdefault('LEAN_NUM_THREADS','4')

def run(name,*cmd,env=None):
    print(time.strftime('%Y-%m-%d %H:%M:%S'), name,flush=True)
    path=LOG/(name+'.txt')
    with path.open('wb') as f:
        code=sp.call(cmd,cwd=ROOT,env=env,stdout=f,stderr=sp.STDOUT)
    s=path.read_text(encoding='utf-8',errors='replace')
    if code:
        raise SystemExit(f"{name} failed ({code})\n{s[-3000:]}")
    return s

def check_sources(tex):
    if tex is None:
        run('audit1222',sys.executable,'-B','audit1222.py')
        print('Source inventory passed. No TeX input. Skipping the label index and Python table comparison.')
    else:
        if not tex.is_file():
            raise SystemExit(f'Missing requested TeX file: {tex}')
        run('audit1222',sys.executable,'-B','audit1222.py',str(tex))
        run('enclosure1222',sys.executable,'-B','verify_enclosure.py',str(tex))
        print('Source inventory and Appendix A arithmetic passed.')
    data=json.loads((LOG/'stable1222-audit.json').read_bytes())
    if set(data['local_lean_sha256'])!={n+'.lean' for n in ADDED}:
        raise SystemExit('The 1222 Lean source inventory differs from the verification plan.')

def checked(name,env,replay=True):
    src=Path(name+'.lean')
    expected=re.findall(r'^#print axioms (\S+)',src.read_text(encoding='utf8'),re.M)
    s=run(name,'lean',*FLAGS,'-o',str(OUT/(name+'.olean')),str(src),env=env)
    actual = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    if not expected or sorted(k for k,_ in actual)!=sorted(expected):
        raise SystemExit(f"Missing axiom output for {name}: {s[-1500:]}")
    for k,ax in actual:
        extra={i.strip() for i in ax.split(',') if i.strip()}-ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms for {k}: {extra}")
    if replay:
        r=run(name+'-replay','leanchecker','-v',name,env=env)
        if 'replaying '+name not in r:
            raise SystemExit('No replay confirmation for '+name)
    print(name, 'PASS', len(actual), 'axiom reports',flush=True)

def standalone(env,jobs,resume=False):
    # Pure Lean kernel verification, in a separate directory from Lake's oleans.
    dest=ROOT/'.lake'/'kernel1222'
    dest.mkdir(parents=True,exist_ok=True)
    env=dict(env,LEAN_PATH=str(dest),LEAN_NUM_THREADS='1')
    importmap={}
    def visit(name):
        if name not in importmap:
            p=Path(*name.split('.')).with_suffix('.lean')
            ds=re.findall(r'^import (StableHeat\.Cert\.[\w.]+)',p.read_text(encoding='utf8'),re.M)
            importmap[name]=ds
            for d in ds: visit(d)
    visit('StableHeat.Cert.Kernel')
    def build(name):
        f=Path(*name.split('.')).with_suffix('.lean')
        o=dest/f.with_suffix('.olean')
        o.parent.mkdir(parents=True,exist_ok=True)
        if resume and o.is_file() and o.stat().st_mtime >= f.stat().st_mtime and all(
            o.stat().st_mtime >= (dest/Path(*m.split('.')).with_suffix('.olean')).stat().st_mtime
            for m in importmap[name]):
            print('Reused from this build:',name,flush=True)
            return
        run(name,'lean',*FLAGS,'-o',str(o),str(f),env=env)
    done=set()
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done)<len(importmap):
            todo=[m for m,ds in importmap.items() if m not in done and done.issuperset(ds)]
            if not todo: raise SystemExit('Dependency cycle')
            list(pool.map(build,todo))
            done.update(todo)
    audit=dest/'KernelAudit1222.lean'
    audit.write_text('import StableHeat.Cert.Kernel\n#print axioms StableHeat.Cert.certifiedLower\n#print axioms StableHeat.Cert.certifiedUpper\n',encoding='utf8')
    s=run('KernelAudit1222','lean',*FLAGS,str(audit),env=env)
    if s.count('certified')!=2 or s.count('depends on axioms: [propext]')!=2: raise SystemExit(s)
    print(s,'Lean kernel modules checked:',len(done))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--tex',type=Path,default=manuscript(),help='optional original manuscript for label and table checks')
    group=ap.add_mutually_exclusive_group()
    group.add_argument('--source',action='store_true',help='check sources and, if supplied, the TeX labels and Appendix A arithmetic')
    group.add_argument('--kernel',action='store_true',help='only run the two pure Lean integer traces and arithmetic table')
    group.add_argument('--table',action='store_true',help='only run the Lean rational table')
    group.add_argument('--cache',action='store_true',help='fetch the mathlib dependencies for the grouped build')
    group.add_argument('--endpoint',action='store_true',help='run endpoint proofs with previously built StableHeat.Form.Rayleigh')
    group.add_argument('--extra',action='store_true',help='recheck new modules after a successful full base build')
    ap.add_argument('--jobs',type=int,default=3)
    opt=ap.parse_args()
    if opt.jobs<1: ap.error('--jobs must be positive')
    os.environ.pop('LEAN_PATH',None)
    if opt.source or not (opt.kernel or opt.table or opt.endpoint or opt.cache):
        check_sources(opt.tex)
        if opt.source: return
    version=run('lean1222','lean','--version')
    if 'version 4.37.0,' not in version: raise SystemExit(version)
    if opt.table or opt.kernel:
        env=dict(os.environ,LEAN_PATH=str(OUT))
        checked('AnalyticTable1222',env)
        if opt.kernel: standalone(env,opt.jobs)
        return
    if not opt.extra and not opt.endpoint:
        files=[p for d in ('StableHeat','checks') for p in Path(d).rglob('*.lean')]+list(ROOT.glob('*.lean'))
        deps=sorted({dep for f in files for dep in re.findall(r'^import (Mathlib\.[\w.]+)$',f.read_text(encoding='utf8'),re.M)})
        run('cache1222','lake','exe','cache','get',*deps)
        if opt.cache: return
        run('build1222','lake','--wfail','build')
    leanpath=sp.check_output(['lake','env',sys.executable,'-c','import os;print(os.environ["LEAN_PATH"])'],encoding='utf8').strip()
    env=dict(os.environ,LEAN_PATH=leanpath,VERIFY_JOBS=str(opt.jobs))
    if opt.endpoint:
        for name in SPECTRAL: checked(name,env)
        return
    if not opt.extra:
        (OUT/'checks').mkdir(parents=True,exist_ok=True)
        run('supplements1222',sys.executable,'-B','checks/compile_supplements.py',env=env)
        for name in ['Statements','FormulaSignatures','Displays','Inline','Audit']:
            s=run(name,'lean',*FLAGS,f'checks/{name}.lean',env=env)
        for flag in ['AXIOM AUDIT PASSED','Proof types checked against independent targets = 94',
                     'CORRECTION UNDER IDENTICAL HYPOTHESES PASSED','KERNEL DEPENDENCY GRAPH EXPORTED']:
            if flag not in s: raise SystemExit('Missing '+flag)
    for name in ['AlphaStableStep3','RevisedConsistency',*ADDED]: checked(name,env)
    print('stable_1222 Lean supplements and replays passed.' if opt.extra else 'stable_1222 full Lean checks and replays passed.')

if __name__=='__main__': main()
