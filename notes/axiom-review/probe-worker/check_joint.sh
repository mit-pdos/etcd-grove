#!/usr/bin/env bash
# Run from the review checkout root. No baseline olean is on the Lean path.
set -euo pipefail
p=notes/axiom-review/probe-worker
export PYTHONDONTWRITEBYTECODE=1
bash "$p/check_member.sh"
out=$(mktemp -d "$PWD/.lake/JointReview.XXXXXXXX")
python3 "$p/joint.py" "$out"
mapfile -t deps < "$out/deps"
lake build "${deps[@]}"
lake env bash -c '
    export LEAN_PATH="$1:$PWD/.lake/MemberReview:$LEAN_PATH"
    export LEAN_NUM_THREADS=3
    make -C "$1" -j "${JOBS:-8}"
' _ "$out"
python3 - "$out" "${1:-}" <<'PY'
from pathlib import Path
import re
import sys


def checks(path):
    log = path.read_text()
    if "sorryAx" in log or ": error" in log:
        raise SystemExit(f"invalid result in {path}")
    return {name: {item.strip() for item in raw.split(",")}
            for name, raw in re.findall(
                r"^'Perennial\.EtcdGrove\.etcd_dist\.(\w+)' depends on axioms: \[([^\]]*)\]", log, re.M)}


after = checks(Path(sys.argv[1]) / "GuardSafe.out")
baseline = checks(Path(sys.argv[2])) if sys.argv[2] else None
old = "Perennial.EtcdGrove.rafthttp.addPeerToProber.implOk"
for original, joined in [("etcd_safe", "probeSafe"), ("etcd_robust_clientList", "probeClientList"),
                         ("etcd_robust_mixed", "probeMixed")]:
    names = after[joined]
    if old in names:
        raise SystemExit(f"{joined} still uses {old}")
    print(f"{joined}: {len(names)} printed axioms, registration axiom absent")
    if baseline is not None:
        before = baseline[original]
        if before - names != {old} or names - before:
            raise SystemExit(f"unexpected name changes: {before - names}, {names - before}")
        print(f"  {original}: {len(before)}, removed only {old}")
PY
