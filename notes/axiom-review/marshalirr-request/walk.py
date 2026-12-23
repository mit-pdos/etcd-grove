#!/usr/bin/env python3
"""../putrequest-cacheinv/polrun.py with several targets and seeds: run ../putrequest-cacheinv/PolReach.lean over every built
module that has an axiom, or is an exported one, and imports a seed. From the repository's root, after a full `lake build`:
  python3 notes/axiom-review/marshalirr-request/walk.py OUT notes/axiom-review/marshalirr-request/walk-targets.txt SEEDMODULE...
The seeds are in request-premises-list.md, section 8."""
import sys,os,subprocess,re,glob
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,'etc'); import proof_roots as pr
out,tf=sys.argv[1:3]; seeds=sys.argv[3:]; tgs=open(tf).read().split()
STOP= ['pbPutRequestU','pbTxnRequestU','pbPutRequestT','pbTxnRequestT','pbPutRequest','pbTxnRequest']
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
seen=set(seeds);q=list(seeds)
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
        r=subprocess.run(['lake','env','lean','--run',HERE+'/../putrequest-cacheinv/PolReach.lean',*ms,*('--tg='+t for t in tgs),
            *('--stop=Perennial.EtcdGrove.'+s for s in STOP)],capture_output=True,text=True)
        o.write(f"##### group {k} {len(ms)} modules rc {r.returncode}\n{r.stdout}\n{r.stderr[-3000:]}\n"); o.flush(); rc|=r.returncode
        print(k,len(ms),'rc',r.returncode,flush=True)
sys.exit(rc)
