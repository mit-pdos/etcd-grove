#!/usr/bin/env bash
# Runs this issue's tests against antithesishq/hashicorp-raft-formalized@abcc6e40, built as its
# server image is (antithesis-fm/server/Dockerfile: raft with the patches R1-R5 applied).
#
#   run.sh [WORKDIR]          the code as published: TestTimeoutNowRecvBeforeHandoff fails
#   FIX=1 run.sh [WORKDIR]    with fix.patch applied: both tests pass
#   COUNT=N                   runs each test N times (default 1)
#
# Needs git, go (>= 1.26, antithesis-fm/go.mod), python3, java and javac (17+; for
# antithesis-fm/scripts/setup.sh, which fetches tla2tools.jar and compiles the stream operator).
# The streams are written to WORKDIR/streams (the last run's of each test).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
w=${1:-$(mktemp -d)}
rev=abcc6e40ec7a082a480be956981f345aa989664c
mkdir -p "$w"
if [ ! -d "$w/src" ]; then
  git clone -q https://github.com/antithesishq/hashicorp-raft-formalized "$w/src"
  git -C "$w/src" checkout -q "$rev"
  for p in R1 R2 R3 R4 R5; do git -C "$w/src" apply "$(ls "$w"/src/antithesis-fm/patches/$p-*.patch)"; done
  if [ "${FIX:-0}" = 1 ]; then git -C "$w/src" apply "$here/fix.patch"; fi
fi
[ -s "$w/src/antithesis-fm/tracekit/tools/CommunityModules-deps.jar" ] || (cd "$w/src/antithesis-fm" && scripts/setup.sh > /dev/null)
cp "$here/race_harness_test.go" "$here/s2_test.go" "$w/src/antithesis-fm/server/"
cd "$w/src/antithesis-fm"
echo "raft patches: R1 R2 R3 R4 R5; fix.patch: ${FIX:-0}; $(go version)"
RACE_OUT="$w/streams" go test ./server -run 'TestTimeoutNowRecv' -count="${COUNT:-1}" -v 2>&1 \
  | grep -E '^(=== RUN|--- |PASS|FAIL|ok)|s2_test.go'
