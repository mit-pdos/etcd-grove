# Files for notes/pr-verify/etcd-22931.md

| File | What it shows | Revision | Command |
|---|---|---|---|
| `astdiff.go` | the functions whose AST differs between two Go files (comments ignored): `changed *storeTxnWrite.put` only | any | `git -C ~/etcd show pr-etcd-22931^:server/storage/mvcc/kvstore_txn.go > old.go.txt; git -C ~/etcd show pr-etcd-22931:server/storage/mvcc/kvstore_txn.go > new.go.txt; GO111MODULE=off go run astdiff.go old.go.txt new.go.txt` (in a scratch directory) |
| `gotest-fork.log` | the PR's tests (`TestStorePut`, `TestTxnReadOwnRevision`) and the two packages' suites pass | fork branch `pr-etcd-22931-goose-lean` (`6dd480e81`), with the PR's `_test.go` diff applied | `cd server && go test -count=1 ./storage/mvcc/ ./etcdserver/txn/` |
| `gotest-base.log` | the PR's new `TestTxnReadOwnRevision` also passes without the PR (behavior unchanged) | fork pin `fc5c79be4`, with the PR's `server/etcdserver/txn/txn_test.go` diff applied | `cd server && go test -count=1 -run 'TestTxnReadOwnRevision$' ./etcdserver/txn/` |
