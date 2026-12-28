#!/usr/bin/env bash
# From the review checkout root. Isolate the names of the scratch modules.
set -euo pipefail
p=notes/axiom-review/probe-worker
t=notes/axiom-review/probe-response
out=$(mktemp -d "$PWD/.lake/ProbeWitness.XXXXXXXX")
mapfile -t deps < <(sed -nE 's/^(public )?import ((Proof|Net|Spec|Perennial|Code)\..*)$/+\2/p' \
    "$p"/{ProbeCheck,ProbeWitness}.lean "$t"/TimeWitness.lean | sort -u)
lake build "${deps[@]}"
lake env lean -R "$t" -o "$out/TimeWitness.olean" "$t/TimeWitness.lean" > "$out/TimeWitness.out" ||
    { cat "$out/TimeWitness.out"; exit 1; }
lake env lean -R "$p" -o "$out/ProbeCheck.olean" "$p/ProbeCheck.lean" > "$out/ProbeCheck.out" ||
    { cat "$out/ProbeCheck.out"; exit 1; }
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean "$2/ProbeWitness.lean"' _ "$out" "$p" |
    tee "$out/ProbeWitness.out"
if grep -n 'sorryAx' "$out"/*.out; then exit 1; fi
echo "$out"
