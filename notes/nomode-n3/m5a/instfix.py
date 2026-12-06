#!/usr/bin/env python3
"""m5a: an instance whose `(on : Bool)` binder its statement no longer mentions loses it (an
instance cannot have an argument typeclass synthesis cannot infer).  usage: instfix.py ROOT..."""
import os, re, sys
n = 0
for root in sys.argv[1:]:
    for d, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f); s = open(p, encoding='utf-8').read()
            def fix(m):
                head = m.group(0)
                rest = head.replace('(on : Bool) ', '', 1)
                return head if re.search(r"(?<![\w.'])on(?![\w'])", rest.split(':=')[0]) else rest
            t = re.sub(r"^instance [^\n]*\(on : Bool\) (?:.|\n)*?:= (?:by)?", fix, s, flags=re.M)
            if t != s: open(p, 'w', encoding='utf-8').write(t); n += 1
print(n, 'files')
