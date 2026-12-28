#!/bin/bash
# What has run, and which goroutines exist, when etcd's main stores to grpc.EnableTracing (README.md).
# Usage: measure.sh ETCD_CHECKOUT (at the pin; it is copied, not written)
set -e
export GOTOOLCHAIN=${GOTOOLCHAIN:-go1.27.3}
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
mkdir "$t/etcd" "$t/cov"; (cd "$1" && tar cf - --exclude=.git .) | tar xf - -C "$t/etcd"
cd "$t/etcd/server"
[ "$(grep -c '^	grpc.EnableTracing = false$' etcdmain/etcd.go)" = 1 ]
sed -i 's/^	grpc.EnableTracing = false$/	beforeStore()\n&/' etcdmain/etcd.go
cat > etcdmain/zz.go <<'G'
package etcdmain

import (
	"fmt"
	"os"
	"runtime"
	"runtime/coverage"
)

func beforeStore() {
	b := make([]byte, 1<<20)
	fmt.Printf("%d goroutines\n%s\n", runtime.NumGoroutine(), b[:runtime.Stack(b, true)])
	fmt.Println(coverage.WriteMetaDir(os.Getenv("COV")), coverage.WriteCountersDir(os.Getenv("COV")))
	os.Exit(0)
}
G
go build -tags netgo,osusergo -cover -covermode=atomic -coverpkg=google.golang.org/grpc,go.etcd.io/etcd/server/v3 -o "$t/etcd.bin" .
for _ in 1 2 3; do COV="$t/cov" GOCOVERDIR="$t/cov" "$t/etcd.bin"; done
go tool covdata func -i="$t/cov" > "$t/func.txt"
echo "== the functions that read it, and those that start grpc's work:"
grep -E 'grpc/.*\b(NewServer|handleStream|newAttemptLocked|NewClient|Invoke|NewStream|Serve)\b' "$t/func.txt"
echo "== grpc functions that have run, but init:"
awk '$NF != "0.0%"' "$t/func.txt" | grep google.golang.org/grpc | grep -vw init
