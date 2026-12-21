#!/bin/bash
# The evidence of the model of github.com/golang/protobuf v1.5.4's proto (models/golang-protobuf;
# models/README.md, "The protobuf model"): the same tests against the real v1.5.4 (this module's
# go.mod) and against the model (models/golang-protobuf/gomodel.py: v1.5.4 with the model's proto),
# both over the real google.golang.org/protobuf v1.36.12 and etcd's api v3.7.4 messages. Each build
# writes its transcript; the two must be equal.
# Usage: models/internal/pbv1test/run.sh [go test flags]
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
M=$(cd "$D/../.." && pwd)
export GOPROXY=off GOFLAGS=-mod=mod GOTOOLCHAIN=${GOTOOLCHAIN:-local} GOWORK=off
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/real" "$tmp/model"
cd "$D"
echo "== github.com/golang/protobuf v1.5.4"
go vet ./...
PBV1_OUT="$tmp/real" go test -count=1 "$@" ./...
echo "== the model"
python3 "$M/golang-protobuf/gomodel.py" run "$D" vet ./...
PBV1_OUT="$tmp/model" python3 "$M/golang-protobuf/gomodel.py" run "$D" test -count=1 "$@" ./...
echo "== the transcripts"
if cmp -s "$tmp/real/merge.txt" "$tmp/model/merge.txt"; then
  echo "merge.txt: equal ($(wc -l < "$tmp/real/merge.txt") lines)"
else
  echo "merge.txt: DIFFERS"; diff "$tmp/real/merge.txt" "$tmp/model/merge.txt" | head -20; exit 1
fi
echo "pbv1test: ok"
