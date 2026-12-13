#!/usr/bin/env python3
# Deep-fingerprint walk over a tcb json (etc/tcb-report.py's .lake/tcb.json format).
# FIXED 2026-12-10 (lead #8): node ids ("i") are per Lean-run group ({"t":"group"} separators); the old version
# merged all groups into one map and lost 2056 colliding nodes (missed bootstrap.wp_proofRestart for rcLocalIn).
# usage: python3 fpwalk.py TCB.json NAME... -> axioms whose deep fingerprint reaches a def named NAME (or *.NAME)
import json, sys, collections
path = sys.argv[1]; targets = sys.argv[2:]
groups = [[]]
for l in open(path):
    if not l.strip(): continue
    o = json.loads(l)
    if o.get("t") == "group": groups.append([]); continue
    groups[-1].append(o)
axnames = set(); hit = set(); found = set()
for objs in groups:
    axnames |= {o["name"] for o in objs if o.get("t") == "axiom"}
for objs in groups:
    dh = {o["i"]: o for o in objs if o.get("t") == "dh"}
    rev = collections.defaultdict(set)
    for i, o in dh.items():
        for x in o["d"]: rev[x].add(i)
    tid = [i for i, o in dh.items() if any(o["name"] == t or o["name"].endswith("." + t) for t in targets)]
    found |= {dh[i]["name"] for i in tid}
    seen = set(tid); todo = list(tid)
    while todo:
        x = todo.pop()
        for y in rev.get(x, ()):
            if y not in seen: seen.add(y); todo.append(y)
    hit |= {dh[i]["name"] for i in seen} & axnames
print("targets in dh graph:", sorted(found))
print("axioms whose deep fingerprint reaches the targets:", len(hit))
for a in sorted(hit): print("  ", a)
