#!/usr/bin/env python3
"""Does the statement of an axiom still reach txn.putRequestIs with some definitions left out?
Reads .lake/tcb.json (written by etc/tcb-report.py); run from the repository's root:
  python3 notes/axiom-review/putrequest-cacheinv/reachcut.py AXIOM [CUT...]
Names are matched by their ends: EtcdServer.leaseTimeToLive.implOk srvUberOn"""
import sys, json
end = lambda n, s: n == s or n.endswith('.' + s)
ax, cut = sys.argv[1], sys.argv[2:]
groups = []
for l in open('.lake/tcb.json'):
    if not l.strip(): continue
    r = json.loads(l)
    if r['t'] == 'group': groups.append({})
    elif r['t'] == 'dh' and groups: groups[-1][r['i']] = r
found = False
for k, dh in enumerate(groups):
    for s in [i for i, d in dh.items() if end(d['name'], ax)]:
        found = True
        seen, todo, hit = {s}, [s], set()
        while todo:
            d = dh.get(todo.pop())
            if d is None: continue
            if any(end(d['name'], c) for c in cut): hit.add(d['name']); continue
            for y in d['d']:
                if y not in seen: seen.add(y); todo.append(y)
        names = {dh[i]['name'] for i in seen if i in dh}
        print(f"run {k}: {dh[s]['name']}: left out {sorted(hit)}; reaches putRequestIs: {any(end(n, 'txn.putRequestIs') for n in names)}")
sys.exit(0 if found else 'axiom not found')
