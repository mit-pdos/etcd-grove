"""Runs TLC (antithesis-fm's tracekit/check/streamcheck.py) on report streams, several at once, for
the differential test's fixture scripts (gen-fixtures.py, gen-fuzz.py, gen-targeted.py, tlc-dir.py).

HRF names a checkout of antithesishq/hashicorp-raft-formalized (its antithesis-fm/ set up by
scripts/setup.sh: tla2tools.jar and the compiled TraceKit stream operator); java and python3 on PATH.
JOBS (default 8) TLC runs at once.

For each stream it records streamcheck.py's verdict line and, from TLC's output and TraceKit's
notes file, `distinct=N outdeg=M at=K err=E notes=i:name,...` (distinct states found, the maximum
outdegree of the state graph, the last event requested, TLC's error for an ERROR, every note "i
name" in order): verdicts*.txt and extras*.txt.
"""
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile

FM = os.path.join(os.environ.get("HRF", ""), "antithesis-fm")
JOBS = int(os.environ.get("JOBS", "8"))


def check(lines, cfg):
    """TLC on a stream (a list of lines with newlines) under configuration cfg: (verdict, extras)."""
    tmp = tempfile.mkdtemp(prefix="i68tlc-")
    try:
        s = os.path.join(tmp, "s.ndjson")
        with open(s, "w") as f:
            f.writelines(lines)
        open(s + ".eof", "w").close()
        env = dict(os.environ, TRACEKIT_STREAM_CONFIG=cfg, TLC_HEAP=os.environ.get("TLC_HEAP", "2g"))
        p = subprocess.run([sys.executable, "-I", os.path.join(FM, "tracekit/check/streamcheck.py"),
                            os.path.join(FM, "spec/manifest.json"), s],
                           capture_output=True, text=True, env=env)
        v = p.stdout.splitlines()[0][:300] if p.stdout.strip() else "ERROR no output"
        out = open(s + ".tlc.out").read() if os.path.exists(s + ".tlc.out") else ""
        m = re.findall(r"(\d+) distinct states? found", out)
        distinct = m[-1] if m else "-"
        m = re.search(r"the maximum (\d+)", out)
        outdeg = m.group(1) if m else "-"
        notes = []
        if os.path.exists(s + ".progress.notes"):
            notes = [l.split() for l in open(s + ".progress.notes") if l.strip()]
        ns = ",".join("%s:%s" % (a, b) for a, b in notes)
        at = open(s + ".progress").read().strip() if os.path.exists(s + ".progress") else "-"
        # TLC's own error (streamcheck.py's ERROR text starts with the operator-override line).
        err = "-"
        if v.startswith("ERROR"):
            ls = out.splitlines()
            for i, l in enumerate(ls):
                if l.startswith("Error:") or "Attempted" in l or "rror occurred" in l:
                    err = " ".join(x.strip() for x in ls[i:i + 3])
                    break
            err = re.sub(r"\s+", "_", err)[:200]
        return v, "distinct=%s outdeg=%s at=%s err=%s notes=%s" % (distinct, outdeg, at, err, ns)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def check_all(jobs):
    """jobs: list of (lines, cfg); results in order."""
    with concurrent.futures.ThreadPoolExecutor(max_workers=JOBS) as ex:
        return list(ex.map(lambda j: check(j[0], j[1]), jobs))


def config_of(trace):
    """A recorded trace's configuration (its `config` file, default RaftBinding.cfg)."""
    p = os.path.join(FM, "traces", trace, "config")
    return open(p).read().strip() if os.path.exists(p) else "RaftBinding.cfg"
