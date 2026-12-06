#!/usr/bin/env python3
"""m5a: delete the named theorems (the block from its docstring, if any, to the next blank line)
in every .lean file under the roots.  usage: delthm.py NAME,NAME,... ROOT..."""
import os, re, sys
names = set(sys.argv[1].split(','))
for root in sys.argv[2:]:
    for d, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f); L = open(p, encoding='utf-8').read().split('\n')
            out = []; i = 0; hit = []
            while i < len(L):
                m = re.match(r"^(?:@\[[^\]]*\] )?(?:private )?theorem (\S+)", L[i])
                if m and m.group(1) in names:
                    hit.append(m.group(1))
                    # drop a docstring right above
                    if out and out[-1].rstrip().endswith('-/'):
                        k = len(out) - 1
                        while k >= 0 and not out[k].lstrip().startswith('/--'): k -= 1
                        if k >= 0: del out[k:]
                    j = i + 1
                    while j < len(L) and L[j].strip() != '': j += 1
                    i = j + 1 if j < len(L) else j
                    continue
                out.append(L[i]); i += 1
            if hit:
                open(p, 'w', encoding='utf-8').write('\n'.join(out)); print(p, hit)
