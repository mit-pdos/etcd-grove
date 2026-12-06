#!/usr/bin/env python3
"""m5a step 0 (a rename, no meaning change): the auth-on pair takes the plain names.
In the server package (Proof/ and Spec/ .../etcdserver), the auth-off definitions are renamed
`X` -> `XOff` first (they are deleted later in m5a); then everywhere `XOn` -> `X`.
usage: rename0.py   (from the worktree root)"""
import os, re, sys

PAIRS = ['kvInv', 'kvWork', 'srvKVInvs', 'kvCertInv', 'certMapOk']
SRV = ('Proof/go_etcd_io/etcd/server/v3/etcdserver/', 'Spec/go_etcd_io/etcd/server/v3/etcdserver/')

def tok(names):
    return re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(names) + r")(?![A-Za-z0-9_'!?₀-₉])")

OFF = tok(PAIRS)
ON = tok([p + 'On' for p in PAIRS])

roots = [r for r in ('Proof', 'Spec') if os.path.isdir(r)]
n = 0
for root in roots:
    for d, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f)
            s = open(p, encoding='utf-8').read()
            t = s
            if p.startswith(SRV):
                t = OFF.sub(lambda m: m.group(1) + 'Off', t)
            t = ON.sub(lambda m: m.group(1)[:-2], t)
            if t != s:
                open(p, 'w', encoding='utf-8').write(t); n += 1
print(f'{n} files changed')
