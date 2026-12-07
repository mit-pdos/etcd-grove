#!/usr/bin/env python3
"""m5a: the merged `kvInv` is `inv kvMainN … ∗ □ (… → kvShareInv γk)`: an opener
`iunfold kvInv at H` directly followed by `iinv H …` first splits off the share clause and
states the mask's inclusion (`kvMainN_sub`, and `kvMainN_sub_of hE` when the theorem has an
`hE : ↑kvN ⊆ E`).  usage: openers.py FILE..."""
import re, sys
for p in sys.argv[1:]:
    L = open(p, encoding='utf-8').read().split('\n'); out = []; n = 0
    i = 0
    while i < len(L):
        l = L[i]; out.append(l)
        m = re.match(r'^(\s*)iunfold kvInv at (\w+)\s*$', l)
        if m and i + 1 < len(L):
            ind, h = m.group(1), m.group(2)
            # look ahead to the iinv (skip `have` lines)
            j = i + 1
            while j < len(L) and re.match(r'^\s*have ', L[j]): j += 1
            if j < len(L) and re.match(rf'^\s*iinv {h}\b', L[j]):
                out.append(f'{ind}icases {h} with ⟨#{h}, -⟩')
                # the theorem's hE
                k = i
                while k > 0 and not re.match(r'^(theorem|lemma|private theorem)\b', L[k]): k -= 1
                hdr = '\n'.join(L[k:i])
                hm = re.search(r'\((\w+) : ↑kvN ⊆ (\w+)\)', hdr)
                if hm:
                    out.append(f'{ind}have HkvM := kvMainN_sub_of {hm.group(1)}')
                else:
                    out.append(f'{ind}have HkvM := kvMainN_sub')
                n += 1
        i += 1
    if n:
        open(p, 'w', encoding='utf-8').write('\n'.join(out)); print(p, n)
