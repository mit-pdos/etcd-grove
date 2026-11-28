import json,collections,sys
from datetime import datetime
import os
W=os.environ.get('JOURNALS','/root/.claude-stanford/projects/-shared-etcd-grove/800548ee-54c9-4b64-8b61-7907df0fcf4c/subagents/workflows/')
def jr(w):
    out=[]
    try:
        f=W+w+'/journal.jsonl'
        if not os.path.exists(f): f=W+w+'.jsonl'
        for l in open(f):
            e=json.loads(l)
            if e.get('type')=='result':
                r=e.get('result')
                if isinstance(r,dict) and 'pr' in r: out.append(r)
                elif isinstance(r,dict):
                    for k in ('stage1','stage2'): out+= [x for x in r.get(k,[]) if x]
    except FileNotFoundError: pass
    return out
f=lambda s: datetime.fromisoformat(s.replace('Z','+00:00'))
def dur(r):
    try: return (f(r['end_utc'])-f(r['start_utc'])).total_seconds()
    except: return 0
attempts=collections.defaultdict(list)
for w in sys.argv[1:]:
    for r in jr(w): attempts[r['pr']].append(r)
tok=collections.defaultdict(collections.Counter)
for l in open('tokens-all.jsonl'):
    t=json.loads(l)
    if t['pr']: 
        c=tok[t['pr']]; c['out']+=t['output_tokens']; c['cr']+=t['cache_read_input_tokens']; c['cw']+=t['cache_creation_input_tokens']; c['in']+=t['input_tokens']
items={i['n']:i for i in json.load(open('items.json'))}
tri=json.load(open('triage.json'))
rows=[]
for o in tri:
    n=o['number']; a=attempts.get(n,[])
    if not a:
        rows.append(dict(pr=n,title=o['title'],tier='C' if n not in items else items[n]['tier'],outcome='untouched' if n not in items else 'missing',attempts=0)); continue
    last=a[-1]
    la=last.get('total_lean_lines_added', last.get('lean_lines_added')) if len(a)>1 else last.get('lean_lines_added')
    lr=last.get('total_lean_lines_removed', last.get('lean_lines_removed')) if len(a)>1 else last.get('lean_lines_removed')
    t=tok[n]
    rows.append(dict(pr=n,title=o['title'],tier=items[n]['tier'],draft=o['draft'],outcome=last['outcome'],first_outcome=a[0]['outcome'],attempts=len(a),
        wall_min=round(sum(dur(x) for x in a)/60), vm_builds=sum(x.get('vm_builds') or 0 for x in a), vm_min=round(sum(x.get('vm_build_seconds') or 0 for x in a)/60),
        lean_add=la, lean_del=lr, out_tok=t['out'], input_tok=t['in']+t['cr']+t['cw'], cache_read=t['cr'],
        new_axioms=sum(len(x.get('new_axioms') or []) for x in a[-1:]), axioms_unchanged=last.get('theorem_axioms_unchanged'), functions=len(items[n]['verified_changed'])))
json.dump(rows,open('table.json','w'),indent=1)
c=collections.Counter(r['outcome'] for r in rows); print(c)
import statistics as st
for tier in 'AB':
    for oc in ('proved','no-proof-change','proved-new-axioms'):
        rs=[r for r in rows if r['tier']==tier and r['outcome']==oc]
        if rs: print(tier,oc,len(rs),'wall med',st.median(r['wall_min'] for r in rs),'out tok med',st.median(r['out_tok'] for r in rs),'lean med',st.median((r['lean_add'] or 0)+(r['lean_del'] or 0) for r in rs))
