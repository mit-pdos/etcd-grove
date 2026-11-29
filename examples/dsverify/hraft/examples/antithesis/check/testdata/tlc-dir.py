#!/usr/bin/env python3
"""Checks every stream DIR/*.ndjson (or .ndjson.gz) with TLC and writes DIR/verdicts.txt and
DIR/extras.txt in the format of verdicts.txt (source `harness`), for diff_test.go's
EXTRA_VERDICTS=DIR/verdicts.txt (e.g. streams of our harness). Needs what gen-fixtures.py needs.

    HRF=/path/to/hashicorp-raft-formalized python3 -I testdata/tlc-dir.py DIR [CONFIG]

CONFIG: a RaftBinding*.cfg name (default RaftBinding.cfg); a stream with a sibling
<stream>.config file uses the configuration it names.
"""
import gzip
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import tlcrun  # noqa: E402

d = os.path.abspath(sys.argv[1])
default = sys.argv[2] if len(sys.argv) > 2 else "RaftBinding.cfg"
files = sorted(f for f in os.listdir(d) if f.endswith(".ndjson") or f.endswith(".ndjson.gz"))
jobs = []
for f in files:
    p = os.path.join(d, f)
    op = gzip.open if f.endswith(".gz") else open
    lines = [l if l.endswith("\n") else l + "\n" for l in op(p, "rt") if l.strip()]
    c = p.rsplit(".ndjson", 1)[0] + ".config"
    jobs.append((lines, open(c).read().strip() if os.path.exists(c) else default))
results = tlcrun.check_all(jobs)
with open(os.path.join(d, "verdicts.txt"), "w") as vf, open(os.path.join(d, "extras.txt"), "w") as xf:
    for f, (lines, cfg), (v, x) in zip(files, jobs, results):
        vf.write("harness %s %s 0 %s\n" % (f, cfg, v))
        xf.write("%s %s\n" % (f, x))
        print(f, v[:120])
