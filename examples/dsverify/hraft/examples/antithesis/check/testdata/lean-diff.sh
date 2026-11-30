#!/bin/sh
# The Lean transcription's differential test (as etcd's examples/raft/antithesis/check/testdata/
# lean-diff.sh): export the fixtures of the verdicts files (default: the three committed ones)
# with the Go's verdicts, and check HraftCheck.run's verdict against TLC's on each, in
# $LEAN_DIFF_JOBS (default 32) interpreters in parallel, each on a share of the fixtures. Needs a
# built tree (`lake build
# Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Check`) and go.
set -e
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../../../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$here/.."
if [ $# -eq 0 ]; then
	set -- testdata/verdicts.txt testdata/verdicts-fuzz.txt testdata/verdicts-targeted.txt
fi
go run ./cmd/leanexport "$@" > "$tmp/fixtures.ndjson"
jobs=${LEAN_DIFF_JOBS:-32}
# Shares of the fixtures dealt round robin (the large streams spread over the interpreters).
awk -v n="$jobs" -v d="$tmp" '{ print > (d "/part." (NR % n)) }' "$tmp/fixtures.ndjson"
cd "$root"
for p in "$tmp"/part.*; do
	lake env lean --run examples/dsverify/hraft/examples/antithesis/check/testdata/LeanDiff.lean "$p" > "$p.out" 2>&1 &
done
wait
cat "$tmp"/part.*.out | grep -v '^agree ' || true
total=$(wc -l < "$tmp/fixtures.ndjson")
done_=$(cat "$tmp"/part.*.out | awk '/^agree / { n += $2 + $4 } END { print n + 0 }')
if [ "$done_" -ne "$total" ]; then
	echo "only $done_ of the $total fixtures were checked (an interpreter failed)"
	exit 1
fi
awk '/^agree / { a += $2; d += $4 } END { print "agree " a " disagree " d; exit (d != 0) }' "$tmp"/part.*.out
