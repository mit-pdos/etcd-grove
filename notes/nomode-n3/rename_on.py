#!/usr/bin/env python3
"""After drop_st0.py: the auth-on model's names become the fold's (`kvModelOn` -> `kvModel`,
`kvLeasesOn` -> `kvLeases`, `srvAuthAtLog` -> `kvAuth`, `kvStOn` -> `kvModelSt`). In an
`unfold`/`simp`/`dsimp`/`delta` list the old name unfolds to the fold: `kvModel kvFold`.
usage: rename_on.py ROOT...   (the definitions themselves are deleted by hand)"""
import os, re, sys

REN = {'kvModelOn': ('kvModel', ['kvFold']), 'kvLeasesOn': ('kvLeases', ['kvFold']),
       'srvAuthAtLog': ('kvAuth', ['kvFold']), 'kvStOn': ('kvModelSt', [])}
TOK = re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(REN) + r")(?![A-Za-z0-9_'!?₀-₉])")
UNF = re.compile(r'\b(unfold|iunfold|delta)\b([^\n]*)')
SIMPL = re.compile(r'\b(simp only|simp|dsimp only|dsimp|simp_all only|simp_all|rw|erw|unfold_let)\s*\[([^\]]*)\]')

def unfold_line(m):
    kw, rest = m.group(1), m.group(2)
    # names up to ' at ' / ';' / end
    cut = len(rest)
    for sep in (' at ', ';', ' <;>', ' with '):
        p = rest.find(sep)
        if p >= 0: cut = min(cut, p)
    names, tail = rest[:cut], rest[cut:]
    toks = names.split(); out = []; tail_x = []
    if not any(t in REN for t in toks): return m.group(0)
    for t in toks:
        if t in REN:
            new, extra = REN[t]
            if new not in out and new not in toks: out.append(new)
            for x in extra:
                if x not in tail_x and x not in toks: tail_x.append(x)
        elif t not in out: out.append(t)
    out += [x for x in tail_x if x not in out]
    lead = names[:len(names) - len(names.lstrip())]
    return kw + lead + ' '.join(out) + (' ' if names.endswith(' ') else '') + tail

def simp_list(m):
    kw, body = m.group(1), m.group(2)
    if kw in ('rw', 'erw'):
        return m.group(0)
    items = [x.strip() for x in body.split(',')]
    if not any(it in REN for it in items): return m.group(0)
    present = set(items); added = set()
    def sub(t):
        new, extra = REN[t.group(1)]
        xs = [new] + [x for x in extra if x not in present and x not in added]
        added.update(xs)
        return ', '.join(xs)
    body2 = re.sub(r"(?<![A-Za-z0-9_'.←])(" + '|'.join(REN) + r")(?![A-Za-z0-9_'!?₀-₉])", sub, body)
    return f'{kw} [{body2}]'

def main():
    for r in sys.argv[1:]:
        for dp, dn, fn in os.walk(r):
            for x in fn:
                if not x.endswith('.lean'): continue
                f = os.path.join(dp, x); s = open(f, encoding='utf-8').read(); o = s
                if not TOK.search(s): continue
                s = UNF.sub(unfold_line, s)
                s = SIMPL.sub(simp_list, s)
                s = TOK.sub(lambda m: REN[m.group(1)][0], s)
                if s != o: open(f, 'w', encoding='utf-8').write(s); print(f)

if __name__ == '__main__':
    main()
