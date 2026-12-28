#!/bin/bash
# The tests of the unique model (models/unique; models/README.md): the same tests against Go 1.27.3's
# unique and against the model (an overlay of the toolchain's source, models/goroot.py).
# The overlay needs a go1.27.3 toolchain outside the module cache (as internal/jsonstreamtest/run.sh):
# GO127 (default ~/sdk/go1.27.3), else a copy of the module cache's in .lake/go1.27.3 (made once).
# Usage: models/internal/uniquedifftest/run.sh [go test flags]
set -euo pipefail
M=$(cd "$(dirname "$0")/../.." && pwd)
cd "$M"
GO127=${GO127:-$HOME/sdk/go1.27.3}
if ! [ -x "$GO127/bin/go" ]; then
  GO127="$M/../.lake/go1.27.3"
  if ! [ -x "$GO127/bin/go" ]; then
    src=$(GOTOOLCHAIN=go1.27.3 go env GOROOT)
    mkdir -p "$M/../.lake"
    cp -r "$src" "$GO127.tmp" && chmod -R u+w "$GO127.tmp" && mv "$GO127.tmp" "$GO127"
  fi
fi
export PATH="$GO127/bin:$PATH" GOWORK=off GOTOOLCHAIN=local
[ "$(go env GOVERSION)" = go1.27.3 ] || { echo "run.sh: go1.27.3 is needed (GO127)"; exit 1; }
ov=$(python3 goroot.py overlay "$M/../.lake/models/overlay-unique.json" --pkg unique)
echo "== Go's unique"
go vet ./internal/uniquedifftest/
go test -count=1 "$@" ./internal/uniquedifftest/
go test -race -count=1 "$@" ./internal/uniquedifftest/
echo "== the model (models/unique)"
go vet -overlay "$ov" ./internal/uniquedifftest/
go test -count=1 -overlay "$ov" "$@" ./internal/uniquedifftest/
go test -race -count=1 -overlay "$ov" "$@" ./internal/uniquedifftest/
echo "uniquedifftest: ok"
