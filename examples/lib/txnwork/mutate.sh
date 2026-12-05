#!/usr/bin/env bash
# The mutation test of the KV workload (member_test.go): TestMember against a copy of the etcd
# fork's server module at the examples' pin with one bug's fix reverted. The workload must fail
# (porcupine Illegal, or the member panics); at the pin (`go test ./lib/txnwork -run TestMember`)
# it passes.
#
#   examples/lib/txnwork/mutate.sh BUG [TXNWORK_OPS]
#
# The workload is drawn with $TXNWORK_SIZES (default small: member_test.go's smallSizes, the same
# uniform distributions over 8 keys and up to 4 operations a branch; at the Full sizes almost every
# transaction is refused for too many operations or a key written twice, so a run hits the trigger
# too rarely to finish).
#
# BUG is one of:
#   delete-then-ignore-put   issues/etcd-txn-delete-then-ignore-put: checkIntervals reads a
#                            from-key delete's range end "\x00" literally (the fix, etcd-io/etcd#22395,
#                            cherry-picked in the fork as 249d76bea, reverted)
#
# The copy is made in ${TXNWORK_MUTATE_DIR:-/tmp/txnwork-mutate}/<BUG> (overwritten on each run),
# used through a temporary go.mod there (go test -modfile): the examples' go.mod is not changed.
set -euo pipefail

bug=${1:?usage: mutate.sh BUG [TXNWORK_OPS]}
ops=${2:-3000}
here=$(cd "$(dirname "$0")/../.." && pwd) # examples/
cd "$here"

ver=$(go list -m -f '{{.Replace.Version}}' go.etcd.io/etcd/server/v3)
src=$(go env GOMODCACHE)/github.com/upamanyus/etcd/server/v3@$ver
[ -d "$src" ] || go mod download github.com/upamanyus/etcd/server/v3@"$ver"

work=${TXNWORK_MUTATE_DIR:-/tmp/txnwork-mutate}/$bug
mkdir -p "$work/server"
chmod -R u+w "$work/server"
cp -r --no-preserve=mode "$src/." "$work/server/"

case "$bug" in
delete-then-ignore-put)
    f=$work/server/etcdserver/api/v3rpc/key.go
    grep -q 'if len(rangeEnd) == 1 && rangeEnd\[0\] == 0 {' "$f"
    sed -i 's/if len(rangeEnd) == 1 \&\& rangeEnd\[0\] == 0 {/if false { \/\/ mutation: the fix reverted/' "$f"
    ;;
*)
    echo "unknown bug $bug" >&2
    exit 2
    ;;
esac

cp go.mod "$work/test.mod"
cp go.sum "$work/test.sum"
go mod edit -modfile="$work/test.mod" -replace=go.etcd.io/etcd/server/v3="$work/server"
sizes=${TXNWORK_SIZES:-small}
echo "mutation $bug: $work/server; TestMember with TXNWORK_OPS=$ops TXNWORK_SIZES=$sizes"
TXNWORK_SIZES=$sizes TXNWORK_OPS=$ops go test -modfile="$work/test.mod" ./lib/txnwork -run '^TestMember$' -count=1 -v
