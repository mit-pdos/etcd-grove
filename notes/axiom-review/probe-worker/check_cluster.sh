#!/usr/bin/env bash
# Run on the proof VM after check_member.sh and check_guarded.sh.
set -euo pipefail
base=$(realpath "${1:?pass the built checkout of 244a2f5791a}")
test "$(git -C "$base" write-tree)" = 005799fd8fb40f4840c1f2e9990ab1b717864ab5
git -C "$base" diff --quiet
p=$PWD/notes/axiom-review/probe-worker
out=$PWD/.lake/GuardReview
review=$PWD/.lake/MemberReview
test -s "$out/GuardLaws.olean"
test -s "$review/ProbeLink.olean"
export PYTHONDONTWRITEBYTECODE=1
for name in Writer Disk Cluster Methods; do
    python3 "$p/guard_cluster.py" "$name" > "$out/Guard$name.lean"
done
python3 "$p/guard_safe.py" > "$out/GuardSafe.lean"
# Use the initializer order and actual package table from the constructor
# checkout. GuardInterface supplies the registry definition and persistence.
{
    echo 'import GuardInterface'
    (cd "$base" && python3 "$p/server_boot.py")
} > "$out/GuardBoot.lean"
m1=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1
cat > "$out/GuardBase.lean" <<LEAN
import $m1.Results
import $m1.MaintRobustLinked
#print axioms Perennial.EtcdGrove.etcd_dist.clusterStartDCC_maint
#print axioms Perennial.EtcdGrove.etcd_dist.etcd_safe
#print axioms Perennial.EtcdGrove.etcd_dist.etcd_robust_clientList
#print axioms Perennial.EtcdGrove.etcd_dist.etcd_robust_mixed
LEAN
check() (
    local path="$out" mod="Guard$1"
    if [[ $1 == Methods ]]; then
        path="$review"
    else
        cd "$base"
    fi
    lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -R "$2" -o "$2/$3.olean" "$2/$3.lean"' \
        _ "$path" "$out" "$mod" > "$out/$mod.out" 2>&1 ||
        { grep -m10 -A4 -E 'error[:(]' "$out/$mod.out" || tail -40 "$out/$mod.out"; exit 1; }
    echo "Checked $mod"
)
check Base &
baseline=$!
check Methods &
methods=$!
check Boot &
boot=$!
(check Writer && check Disk) &
disk=$!
status=0
for job in "$baseline" "$methods" "$boot" "$disk"; do
    wait "$job" || status=1
done
if ((status)); then exit 1; fi
check Cluster
check Safe
cd "$out"
python3 - <<'PY'
from pathlib import Path
import re


def checks(name):
    log = Path('Guard' + name + '.out').read_text()
    if 'sorryAx' in log or ': error' in log:
        raise SystemExit('check failed in ' + name)
    return {thm: {entry.strip() for entry in raw.split(',')}
            for thm, raw in re.findall(r"^'Perennial\.EtcdGrove\.etcd_dist\.(\w+)' depends on axioms: \[([^\]]*)\]", log, re.M)}


methods = checks('Methods')['guardMethods']
baseline = checks('Base')
results = {**checks('Cluster'), **checks('Safe')}
for old, new in [('clusterStartDCC_maint', 'guardMaint'), ('etcd_safe', 'guardSafe'),
                 ('etcd_robust_clientList', 'guardClientList'), ('etcd_robust_mixed', 'guardMixed')]:
    before, after = baseline[old], results[new] | methods
    print(f"{old}: baseline {len(before)}, conditional {len(results[new])}, methods {len(methods)}, union {len(after)}")
    if before - after != {'Perennial.EtcdGrove.rafthttp.addPeerToProber.implOk'} or after - before:
        raise SystemExit(f"unexpected difference: {before - after}, {after - before}")
PY
