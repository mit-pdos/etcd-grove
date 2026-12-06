#!/usr/bin/env python3
"""m5a: a model dispatcher `def X (on : Bool) ... := match on with | false => A | true => B` keeps its
`true` arm: `def X (_on : Bool) ... := B` (the argument is dropped later, with its callers).
The `X_false` bridge (`X false … = …off… := rfl`) is deleted.
usage: collapse.py FILE:NAME ..."""
import re, sys

def collapse(path, name):
    lines = open(path, encoding='utf-8').read().split('\n')
    # find def
    di = next(i for i, l in enumerate(lines) if re.match(rf'^(@\[[^\]]*\] )?(noncomputable )?def {re.escape(name)} ', l))
    # header until ':=' line
    hi = di
    while ':=' not in lines[hi]: hi += 1
    for k in range(di, hi + 1):
        lines[k] = re.sub(r'\(on : Bool\)', '(_on : Bool)', lines[k])
    mi = hi + 1
    assert lines[mi].strip() == 'match on with', (path, name, lines[mi])
    arms = {}; cur = None; j = mi + 1
    while j < len(lines):
        l = lines[j]
        m = re.match(r'^\s*\| (true|false) => ?(.*)$', l)
        if m:
            cur = m.group(1); arms[cur] = [m.group(2)]; j += 1; continue
        if l.strip() == '' or not l.startswith('  '):
            break
        arms[cur].append(l); j += 1
    body = arms['true']
    ind = '  '
    first = body[0]
    out = [ind + first] + body[1:] if first else body[1:]
    lines[mi:j] = out
    s = '\n'.join(lines)
    # delete X_false theorem (until the next blank line)
    s = re.sub(rf'\n(/--(?:(?!-/).)*?-/\n)?theorem {re.escape(name)}_false\b.*?\n\n', '\n\n', s, flags=re.S)
    open(path, 'w', encoding='utf-8').write(s)

for a in sys.argv[1:]:
    p, n = a.rsplit(':', 1)
    collapse(p, n)
    print('collapsed', n)
