#!/usr/bin/env python3
"""m5a step 3: E.authOn -> ρ.kv.au (or γr.kv.au where no ρ is bound) in code lines (not comments) of the
given spec/proof files."""
import re, sys
for p in sys.argv[1:]:
    s = open(p).read()
    key = 'ρ.kv.au' if re.search(r'\(ρ\s*:\s*ReqNames\)|\bρ\b\s*:', s) or ' ρ ' in s else 'γr.kv.au'
    out = []; depth = 0
    for line in s.split('\n'):
        if depth == 0 and '/-' not in line and 'E.authOn' in line:
            code, sep, com = line.partition('--')
            code = code.replace('E.authOn', key)
            line = code + sep + com
        depth += line.count('/-') - line.count('-/')
        out.append(line)
    n = '\n'.join(out)
    if n != s:
        open(p, 'w').write(n); print(p, key)
