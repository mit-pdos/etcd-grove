#!/usr/bin/env python3
"""m5a: a model dispatcher whose mode argument is unused (`collapse.py`) loses it: the binder
`(_on : Bool)` in its definition, and the argument at every use (`X on …`, `X E.authOn …`,
`X true …`, `X C.isOn …`, `X (GF := GF) γ.authOn …`).
usage: drop_arg.py NAME,NAME,... ROOT..."""
import os, re, sys
names = sys.argv[1].split(',')
roots = sys.argv[2:]
N = '|'.join(map(re.escape, names))
ARG = r"(?:true|false|_?on'?|[A-Za-zγρΓ][\w.'γρΓ]*\.(?:authOn|isOn)|\([^()]*\)\.isOn)(?![\w'])"
USE = re.compile(rf"(?<![\w.'])({N})((?:\s+\((?:GF|hG) := (?:GF|hG)\))*)\s+{ARG}")
DEF = re.compile(rf"^((?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?def ({N})\s+)\((?:_on|on) : Bool\)\s*", re.M)
n = 0
for root in roots:
    for d, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f)
            s = open(p, encoding='utf-8').read()
            t = DEF.sub(lambda m: m.group(1), s)
            t = USE.sub(lambda m: m.group(1) + m.group(2), t)
            if t != s:
                open(p, 'w', encoding='utf-8').write(t); n += 1
print(n, 'files')
