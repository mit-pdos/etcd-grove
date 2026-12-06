#!/usr/bin/env python3
"""m5a: the merged `kvInv` is opened at `kvMainN`, a client's atomic update is at `(⊤ \\ srvRaftN) \\ kvN`:
before the `aupd_aacc` at the given lines, shrink the mask (`kvN_diff_main`), and before each
`imod Hclose` after it in its branch, restore it.  usage: maskshrink.py FILE LINE..."""
import re, sys
p = sys.argv[1]; lines = sorted(map(int, sys.argv[2:]), reverse=True)
L = open(p, encoding='utf-8').read().split('\n')
for ln in lines:
    i = ln - 1
    ind = re.match(r'\s*', L[i]).group(0)
    # the branch: from i to the first later line indented less than `ind` that starts a bullet/theorem
    j = i + 1
    while j < len(L):  # NOTE: crude; check the result by hand
        l = L[j]
        if l.strip() and len(re.match(r'\s*', l).group(0)) < len(ind) - 2 + 0 and (l.lstrip().startswith('·') or not l.startswith(' ')):
            break
        j += 1
    for k in range(j - 1, i, -1):
        if L[k].strip().startswith('imod Hclose'):
            ind2 = re.match(r'\s*', L[k]).group(0)
            L.insert(k, ind2 + 'imod Hmb with -')
    L.insert(i, ind + 'imod (fupd_mask_subseteq (kvN_diff_main (⊤ \\ ↑srvRaftN))) with Hmb')
open(p, 'w', encoding='utf-8').write('\n'.join(L))
