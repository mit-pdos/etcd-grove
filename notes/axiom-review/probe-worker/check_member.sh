#!/usr/bin/env bash
# Run from the repository root. Keep scratch modules off the normal search path.
set -euo pipefail
p=notes/axiom-review/probe-worker
out=.lake/MemberReview
mkdir -p "$out"
python3 "$p/server_boot.py" > "$out/ProbeBoot.lean"
python3 "$p/server_link.py" > "$out/ProbeLink.lean"
python3 "$p/member_boot.py" > "$out/ProbeMember.lean"
dist=Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist
mapfile -t deps < <(sed -nE 's/^(public )?import ((Proof|Net|Spec|Perennial)\..*)$/+\2/p' \
    "$out"/{ProbeBoot,ProbeLink,ProbeMember}.lean | sort -u)
lake build "${deps[@]}" "+$dist.NewServerDist" "+$dist.server.MainLogger" \
    "+$dist.server.MainDeploymentLogger" "+$dist.server.MainDeployment"
check_module() {
    lake env lean -R "$out" -o "$out/$1.olean" "$out/$1.lean" > "$out/$1.out" 2>&1 ||
        { tail -80 "$out/$1.out"; return 1; }
}
check_module ProbeBoot &
boot=$!
check_module ProbeLink &
link=$!
status=0
wait "$boot" || status=1
wait "$link" || status=1
if ((status)); then exit 1; fi
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$1/ProbeMember.lean"' _ "$out" \
    > "$out/ProbeMember.out" 2>&1 || { tail -100 "$out/ProbeMember.out"; exit 1; }
if grep -H 'sorryAx' "$out"/{ProbeBoot,ProbeLink,ProbeMember}.out; then exit 1; fi
grep 'member_crash_boot_R_any_at_input.*depends on axioms' "$out/ProbeMember.out"
