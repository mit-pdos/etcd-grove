#!/usr/bin/env python3
"""Run PolReach.lean over every built module that has an axiom, or is a Results/TopLevelRobustness/TopLevelDefs/
Link/MainLinked/Adequacy* module, and imports SEEDMODULE. From the repository's root, after `lake build` of all libraries:
  python3 notes/axiom-review/putrequest-cacheinv/polrun.py OUT Perennial.EtcdGrove.txn.putRequestIs \\
    Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
Further arguments replace STOP, the wire models listed as entries (names below Perennial.EtcdGrove)."""
import sys,os,subprocess,re,glob
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,'etc'); import proof_roots as pr
out,tg,seed=sys.argv[1:4]
STOP=sys.argv[4:] or ['pbPutRequest','pbTxnRequest','pbPutRequestT','pbTxnRequestT']
IMP=re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)",re.M)
files=subprocess.run("git ls-files '*.lean' 2>/dev/null || true",shell=True,capture_output=True,text=True).stdout.split()
if not files:
    files=[f for d in ("Proof","Spec","Robustness","Code","GeneratedProof","TrustedCode","ManualProof","GooseLang")+tuple(pr.PART_ROOTS) for f in glob.glob(d+"/**/*.lean",recursive=True)]
imps={};axm=set()
for f in files:
    if f.startswith(('old/','notes/','scratch/','.')): continue
    t=open(f,encoding='utf-8').read(); m=f[:-5].replace('/','.')
    imps[m]=IMP.findall(t[:40000])
    if re.search(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected )*axiom ',t,re.M): axm.add(m)
rev={}
for m,l in imps.items():
    for i in l: rev.setdefault(i,set()).add(m)
seen={seed};q=[seed]
while q:
    for n in rev.get(q.pop(),()):
        if n not in seen: seen.add(n);q.append(n)
allax=len(axm)
ends=('.TopLevelRobustness','.TopLevelDefs','.Results','.Link','.MainLinked')
tops=[m for m in seen if m.startswith(tuple(pr.PROJECT_MODS)) and (m.endswith(ends) or 'Adequacy' in m.rsplit('.',1)[1])]
mods=sorted(set(tops)|(axm&seen))
print(f"axiom modules {allax}, of them importing the seed {len(axm&seen)}; exported modules importing it {len(tops)}",flush=True)
ol=lambda m: os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
miss=[m for m in mods if not ol(m)]; mods=[m for m in mods if ol(m)]
print('no olean (skipped):',miss,flush=True)
groups={}
for m in mods: groups.setdefault(pr.parts_reached(m),[]).append(m)
rc=0
with open(out,'w') as o:
    for k,ms in groups.items():
        r=subprocess.run(['lake','env','lean','--run',HERE+'/PolReach.lean',*ms,f'--tg={tg}',
            *('--stop=Perennial.EtcdGrove.'+s for s in STOP)],capture_output=True,text=True)
        o.write(f"##### group {k} {len(ms)} modules rc {r.returncode}\n{r.stdout}\n{r.stderr[-3000:]}\n"); o.flush(); rc|=r.returncode
        print(k,len(ms),'rc',r.returncode,flush=True)
sys.exit(rc)
