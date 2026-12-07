#!/usr/bin/env python3
"""m5a: token renames (`OLD=NEW` …) over the given roots; lemma names that merely start with OLD
are left. usage: rename.py OLD=NEW,... ROOT..."""
import os, re, sys
pairs = dict(x.split('=') for x in sys.argv[1].split(','))
TOK = re.compile(r"(?<![A-Za-z0-9_'.])(" + '|'.join(map(re.escape, pairs)) + r")(?![A-Za-z0-9_'!?₀-₉])")
n = 0
for root in sys.argv[2:]:
    for d, _, fs in os.walk(root):
        for f in fs:
            if not f.endswith('.lean'): continue
            p = os.path.join(d, f); s = open(p, encoding='utf-8').read()
            t = TOK.sub(lambda m: pairs[m.group(1)], s)
            if t != s: open(p, 'w', encoding='utf-8').write(t); n += 1
print(n, 'files')
