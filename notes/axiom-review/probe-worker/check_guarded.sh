#!/usr/bin/env bash
# Run after check_member.sh. Use a separately built checkout for the
# constructors until the unconditional generated link is updated.
set -euo pipefail
base=$(realpath "${1:?pass the built checkout of 244a2f5791a}")
test "$(git -C "$base" write-tree)" = 005799fd8fb40f4840c1f2e9990ab1b717864ab5
git -C "$base" diff --quiet
p=notes/axiom-review/probe-worker
review=$PWD/.lake/MemberReview
test -s "$review/ProbeLink.olean"
out=$PWD/.lake/GuardReview
mkdir -p "$out"
for name in Before Interface Fresh Restart Laws Review; do
    python3 "$p/guarded.py" "$name" > "$out/Guard$name.lean"
done
# Check for drift between the two scratch interfaces, including the
# member's exact order of resources and the per-process method premises.
python3 - "$review/ProbeMember.lean" "$out" <<'PYTHON'
import sys
from pathlib import Path

member = Path(sys.argv[1]).read_text()
out = Path(sys.argv[2])
laws = (out / "GuardLaws.lean").read_text()
transport = (out / "GuardReview.lean").read_text()


def between(text, start, end):
    pos = text.index(start)
    return text[pos:text.index(end, pos)]


start = "abbrev MemberDiskI.newServer.law"
disk = between(member, start, "\n\n")
guard = between(laws.replace("newServer.guardLaw", "newServer.law"), start, "\nend laws")
if disk != guard:
    raise SystemExit("member and guarded NewServer laws disagree")
start, end = "    (hProbe :", "probing.timeSpec (hG := hG))"
if between(member, start, end) != between(transport, start, end):
    raise SystemExit("member and transport probe contracts disagree")
PYTHON
check_module() (
    cd "$1"
    lake env bash -c 'LEAN_PATH="$1:$2:$LEAN_PATH" lean -R "$1" -o "$1/$3.olean" "$1/$3.lean"' \
        _ "$out" "$2" "Guard$3" > "$out/Guard$3.out" 2>&1 ||
        { tail -60 "$out/Guard$3.out"; exit 1; }
    echo "Checked Guard$3"
)
check_module "$PWD" "$review" Review &
review_pid=$!
check_module "$base" "$out" Before &
before_pid=$!
check_module "$base" "$out" Interface
check_module "$base" "$out" Fresh &
fresh_pid=$!
check_module "$base" "$out" Restart &
restart_pid=$!
status=0
for job in "$review_pid" "$before_pid" "$fresh_pid" "$restart_pid"; do
    wait "$job" || status=1
done
if ((status)); then exit 1; fi
check_module "$base" "$out" Laws
python3 - "$out" <<'PY'
import re
import sys
from pathlib import Path


def dependencies(name, theorem):
    log = (Path(sys.argv[1]) / f"Guard{name}.out").read_text()
    if "sorryAx" in log:
        raise SystemExit(f"unexpected sorryAx in {name}")
    [printed] = re.findall(r"^'[^']*\." + theorem + r"' depends on axioms: \[([^\]]*)\]", log, re.M)
    return {entry.strip() for entry in printed.split(",")}


before = dependencies("Before", "guardNewServer")
laws = dependencies("Laws", "guardNewServer")
methods = dependencies("Review", "guardTransport")
after = laws | methods
print(f"Baseline {len(before)}, guarded laws {len(laws)}, transport {len(methods)}, union {len(after)}")
print("Removed", before - after, "added", after - before)
if before - after != {"rafthttp.addPeerToProber.implOk"} or after - before:
    raise SystemExit("unexpected change in dependencies")
PY
