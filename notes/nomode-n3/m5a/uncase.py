#!/usr/bin/env python3
"""m5a: in a proof over a mode `on` that no longer matters (its dispatchers lost the mode),
`cases on` followed by two bullets (false, true) keeps the true bullet's tactics.  Also
`cases on <;> X` becomes `X`.  Only top-level (two-space) `cases on` lines of the theorems named.
usage: uncase.py FILE [THEOREM...]   (no theorem: every one)"""
import re, sys
p = sys.argv[1]; only = set(sys.argv[2:])
L = open(p, encoding='utf-8').read().split('\n')
out = []; i = 0; cur = None; n = 0
while i < len(L):
    l = L[i]
    m = re.match(r'^(?:private )?(?:theorem|lemma|instance|def) (\S+)', l)
    if m: cur = m.group(1)
    ok = (not only) or (cur in only)
    m2 = re.match(r'^(\s+)cases on <;> (.*)$', l)
    if ok and m2:
        out.append(m2.group(1) + m2.group(2)); n += 1; i += 1; continue
    m3 = re.match(r'^(\s+)cases on\s*$', l)
    if ok and m3:
        ind = m3.group(1); b = ind + '· '
        # collect bullets at this indent
        blocks = []; j = i + 1
        while j < len(L) and L[j].startswith(b):
            blk = [L[j]]; j += 1
            while j < len(L) and (L[j].startswith(ind + '  ') or L[j].strip() == '') and not L[j].startswith(b):
                if L[j].strip() == '' and (j + 1 >= len(L) or not L[j+1].startswith(ind + '  ')): break
                blk.append(L[j]); j += 1
            blocks.append(blk)
        if len(blocks) == 2:
            tb = blocks[1]
            first = ind + tb[0][len(b):]
            rest = [x[2:] if x.startswith(ind + '  ') else x for x in tb[1:]]
            out.append(first); out.extend(rest); n += 1; i = j; continue
        elif len(blocks) == 1 and j < len(L) and L[j].startswith(ind) and not L[j].startswith(b):
            # `cases on` / `· false-branch` / then true branch unbulleted
            out.extend(L[j:j]); n += 1; i = j; continue
    out.append(l); i += 1
open(p, 'w', encoding='utf-8').write('\n'.join(out))
print(p, n)
