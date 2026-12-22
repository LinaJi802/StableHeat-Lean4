"""Collect verified outputs after a successful run of verify_batches.py.

This script does not execute Lean. It checks source and log integrity and
prepares a small, portable record of the run without any compiled libraries.
"""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import sys
from check1222 import ADDED, ALLOWED, ROOT, LOG, manuscript

sys.argv=['verify_batches.py','--plan']
with contextlib.redirect_stdout(io.StringIO()):
    import verify_batches as run

def check(cond,msg):
    if not cond:
        raise SystemExit(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

evidence=ROOT.parent/('evidence' if manuscript() else 'evidence-lean')
groupdir=evidence/'groups'
groupdir.mkdir(exist_ok=True,parents=True)
build=run.b.OUT
labels=set(run.order.values())-{run.orig_kernel}
labels.update(['BatchAudit1222','RevisionAudit1222'])
source_log=json.loads((LOG/'stable1222-audit.json').read_bytes())
check(set(source_log['local_lean_sha256'])=={n+'.lean' for n in ADDED},'Unexpected supplemental source list')
for fn,digest in source_log['local_lean_sha256'].items():
    check(sha(ROOT/fn)==digest,fn+' changed since the last source audit')
tex=manuscript()
check((sha(tex) if tex else None)==source_log['tex_sha256'],'TeX mismatch')
table={}
reports={}
for label in sorted(labels):
    doc=build/(label+'.json')
    meta=json.loads(doc.read_bytes())
    src=doc.with_suffix('.lean')
    check(sha(src)==meta['source_sha256'] and sha(doc.with_suffix('.olean'))==meta['olean_sha256'],label+' build changed')
    files=meta['modules']
    check(sorted(files)==sorted(n for n,g in run.order.items() if g==label),label+' source list mismatch')
    log=LOG/(label+'.txt')
    s=log.read_text(encoding='utf8')
    check('error:' not in s and 'sorryAx' not in s.replace('Unexpected axioms including sorryAx = 0',''),label+' error')
    expected=re.findall(r'^#print axioms (\S+)',src.read_text(encoding='utf8'),re.M)
    actual=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",s)
    check(sorted(k for k,_ in actual)==sorted(expected),label+' report mismatch')
    for k,ax in actual:
        check(not {v.strip() for v in ax.split(',') if v.strip()}-ALLOWED,k+' axiom mismatch')
    table[label]={'files':len(files),'print_axioms':len(actual),'seconds':meta['elapsed'],'log_sha256':sha(log)}
    if label in run.new_groups:
        mark=build/(label+'-replay.sha256')
        replay=LOG/(label+'-replay.txt')
        check(mark.read_text()==sha(doc) and ('replaying '+label) in replay.read_text(encoding='utf8'),'Missing replay for '+label)
        shutil.copyfile(replay,evidence/replay.name)
        reports[label]=len(actual)
    shutil.copyfile(doc,groupdir/doc.name)
    if s:
        shutil.copyfile(log,evidence/log.name)
records=['KernelAudit1222.txt','kernel-run.txt','lean1222.txt','audit1222.txt','stable1222-audit.json']
if tex:
    records.extend(['enclosure1222.txt','stable1222-statements.csv','stable1222-formulas.csv','stable1222-unmatched-old.csv'])
for fn in records:
    if (LOG/fn).is_file():
        shutil.copyfile(LOG/fn,evidence/fn)
for fn,markers in {'BatchAudit1222.txt':['AXIOM AUDIT PASSED','Proof types checked against independent targets = 94',
        'CORRECTION UNDER IDENTICAL HYPOTHESES PASSED','KERNEL DEPENDENCY GRAPH EXPORTED'],
        'RevisionAudit1222.txt':['Unexpected axioms including sorryAx = 0','Unsafe declarations or dependencies = 0']}.items():
    check(all(m in (evidence/fn).read_text(encoding='utf8') for m in markers),fn+' missing checks')
if tex:
    check('TABLE 1 AND ALL 1000 STEPS PASSED' in (LOG/'enclosure1222.txt').read_text(encoding='utf8'),
          'Missing TeX table verification')
check((evidence/'KernelAudit1222.txt').read_text(encoding='utf8').count('depends on axioms: [propext]')==2,'Unexpected certificate axioms')
for fn in ['BatchAudit1222.lean','RevisionAudit1222.lean']:
    shutil.copyfile(build/fn,evidence/fn)
graph=build/'.lake/verification/dependencies.tsv'
check(graph.stat().st_size>0,'Missing graph')
shutil.copyfile(graph,evidence/graph.name)
stats=dict(github_commit='2bf3de937b53f708443d8c90a8908af08cd6d947',tex=source_log['tex_sha256'],
           original_core=len(run.cores),arithmetic=len(run.arith),supplements=len(run.supp),
           original_independent_targets=94,revision_replays=reports,
           print_axioms_in_groups=sum(v['print_axioms'] for v in table.values()),
           print_axioms_in_revision=sum(reports.values()),groups=table)
(evidence/'results.json').write_text(json.dumps(stats,indent=2),encoding='utf8')
print(json.dumps({k:v for k,v in stats.items() if k!='groups'},indent=2))
