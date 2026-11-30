#!/usr/bin/env python3
"""Records TLC's verdicts on Antithesis's report streams of hashicorp/raft, for the differential
test (diff_test.go), which then runs without Java.

    HRF=/path/to/hashicorp-raft-formalized python3 -I testdata/gen-fixtures.py

Writes, under testdata/:
  traces/<name>.ndjson.gz      Antithesis's recorded streams (antithesis-fm/traces/<name>)
  mutations/<name>.ndjson.gz   each case of antithesis-fm/scripts/mutate.py (`mutate.py expect`),
                               applied to its source trace as scripts/validator-tests.sh does, cut
                               after the event TLC stops at
  verdicts.txt                 one line per stream: source, file, binding config, changed index
                               (mutations; else 0), and streamcheck.py's verdict line
  extras.txt                   one line per stream: file, TLC's distinct states, maximum outdegree
                               and notes (tlcrun.py)
"""
import gzip
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import tlcrun  # noqa: E402

FM = tlcrun.FM


def main():
    jobs, meta = [], []
    for name in sorted(os.listdir(os.path.join(FM, "traces"))):
        lines = [l for l in open(os.path.join(FM, "traces", name, "stream.ndjson")) if l.strip()]
        jobs.append((lines, tlcrun.config_of(name)))
        meta.append(("trace", "traces/%s.ndjson.gz" % name, tlcrun.config_of(name), 0))
    mutate = os.path.join(FM, "scripts/mutate.py")
    expect = subprocess.run([sys.executable, "-I", mutate, "expect"], capture_output=True, text=True).stdout
    tmp = os.path.join(here, ".mut.tmp")
    for line in expect.splitlines():
        mu = line.split()[0]
        src = subprocess.run([sys.executable, "-I", mutate, "source", mu], capture_output=True, text=True).stdout.strip()
        r = subprocess.run([sys.executable, "-I", mutate, mu, os.path.join(FM, "traces", src, "stream.ndjson"), tmp],
                           capture_output=True, text=True)
        if r.returncode != 0:
            print("mutation %s: no place (%s)" % (mu, r.stderr.strip()))
            continue
        lines = [l for l in open(tmp) if l.strip()]
        jobs.append((lines, tlcrun.config_of(src)))
        meta.append(("mutation", "mutations/%s.ndjson.gz" % mu, tlcrun.config_of(src), int(r.stdout.strip())))
    os.remove(tmp)
    results = tlcrun.check_all(jobs)
    for d in ("traces", "mutations"):
        os.makedirs(os.path.join(here, d), exist_ok=True)
    with open(os.path.join(here, "verdicts.txt"), "w") as vf, open(os.path.join(here, "extras.txt"), "w") as xf:
        for (lines, cfg), (src, rel, cfgname, at), (v, x) in zip(jobs, meta, results):
            fs = v.split()
            if src == "mutation" and fs[0] in ("REJECTED", "VIOLATED"):
                lines = lines[:int(fs[1])]
            with gzip.open(os.path.join(here, rel), "wt", compresslevel=9) as f:
                f.writelines(lines)
            vf.write("%s %s %s %d %s\n" % (src, rel, cfgname, at, v))
            xf.write("%s %s\n" % (rel, x))
            print(src, rel, at, v[:100])


main()
