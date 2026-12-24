#!/bin/sh
# Test 4 of request.md: grpc v1.84.0 calls a connection's PassServerTransport. The method's argument type is internal to
# grpc, so the test must be inside grpc's module: this copies the module to a temporary directory and adds the test there.
# Usage: notes/axiom-review/serve-request/passservertransport/run.sh [COUNT]
set -e
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../examples"
export GOTOOLCHAIN="${GOTOOLCHAIN:-go1.27.3}"
go list -m google.golang.org/grpc
grpc=$(go list -m -f '{{.Dir}}' google.golang.org/grpc)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cp -r "$grpc" "$t/grpc"
chmod -R u+w "$t/grpc"
mkdir "$t/grpc/internal/zz"
cp "$here/zz_test.go" "$t/grpc/internal/zz/"
cd "$t/grpc"
go test -count="${1:-1}" ./internal/zz
