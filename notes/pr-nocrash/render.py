import json,collections,statistics as st
rows=json.load(open('table.json'))
W=[r for r in rows if r['attempts']]
L=[]
p=L.append
p('# Re-proving `etcd_safe_nocrash` over every open etcd PR (2026-11-27/28)\n')
p('Base: `lean` @ `c123838fbc`. For each open etcd-io/etcd PR (366 on 2026-11-27), an agent applied the PR to the Goose fork at its pinned revision, re-translated, and re-proved `etcd_safe_nocrash : etcd_robust_nocrash.spec` over the PR\'s code: full `lake build` green, statement and `TopLevelDefs` byte-identical, no `sorry`, `etc/tcb-report.py --collection etc/tcb-collections/etcd-dist.txt --check`. One branch per PR: `pr-nocrash/etcd-<n>` (report `notes/pr-nocrash/etcd-<n>.{md,json}` there); fork branch `pr-<n>-nocrash-goose-lean` in the fork clone. Agents did not see the October `pr-verify/*` runs.\n')
p('Triage (by go/ast diff of non-test files against the functions the theorem verifies): tier A = changes a verified function (83); tier B = changes other declarations in packages the proof reaches (72); tier C = touches none of that (211, no agent).\n')
p('## Outcomes\n')
c=collections.Counter((r['tier'],r['outcome']) for r in rows)
oc=['proved','no-proof-change','proved-new-axioms','axiom-invalidated','pr-bug','not-applicable','stuck','untouched']
p('| outcome | tier A | tier B | tier C |'); p('|---|---|---|---|')
for o in oc: p(f"| {o} | {c[('A',o)]} | {c[('B',o)]} | {c[('C',o)]} |")
p('\n## Effort (medians; wall = sum of the agent attempts\' own start/end; tokens from the agent transcripts, all attempts)\n')
p('| tier | outcome | PRs | wall min | VM build min | Lean lines ± | output tokens | input tokens (incl. cache) |'); p('|---|---|---|---|---|---|---|---|')
for t in 'AB':
  for o in oc[:7]:
    rs=[r for r in W if r['tier']==t and r['outcome']==o]
    if not rs: continue
    m=lambda k: round(st.median(k(r) for r in rs))
    p(f"| {t} | {o} | {len(rs)} | {m(lambda r:r['wall_min'])} | {m(lambda r:r['vm_min'])} | {m(lambda r:(r['lean_add'] or 0)+(r['lean_del'] or 0))} | {m(lambda r:r['out_tok'])} | {m(lambda r:r['input_tok'])} |")
tot=lambda k: sum(k(r) for r in W)
p(f"\nTotals over the {len(W)} PRs with agents: {tot(lambda r:r['wall_min'])/60:.0f} agent-hours, {tot(lambda r:r['out_tok'])/1e6:.1f}M output tokens, {tot(lambda r:r['input_tok'])/1e9:.2f}B input tokens (almost all cache reads).\n")
p('Lean lines: `.lean` files outside `Code/` and `GeneratedProof/`, as each agent counted them (they include regenerated `Link`/`Init`/`PkgTable` files).\n')
p('## Per PR\n')
p('| PR | tier | outcome | attempts | wall min | VM min | Lean + | Lean − | out tok | title |'); p('|---|---|---|---|---|---|---|---|---|---|')
for r in sorted(W,key=lambda r:(r['tier'],oc.index(r['outcome']),r['pr'])):
  p(f"| #{r['pr']} | {r['tier']} | {r['outcome']} | {r['attempts']} | {r['wall_min']} | {r['vm_min']} | {r['lean_add']} | {r['lean_del']} | {r['out_tok']} | {r['title'][:70].replace('|','/')} |")
open('README.md','w').write('\n'.join(L)+'\n')
import csv
with open('effort.tsv','w') as f:
  w=csv.DictWriter(f,fieldnames=list(W[0].keys())+['draft'] ,delimiter='\t',extrasaction='ignore'); w.writeheader(); [w.writerow(r) for r in rows]
