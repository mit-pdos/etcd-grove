# `RequestHeader.String` and `InternalRaftRequest.String` on decoded requests

Evidence for the axioms `RequestHeader.String.implOk` and `InternalRaftRequest.String.implOk`
(coordinator-E, mit-pdos/etcd-grove#102 comment 8007309076; `Proof/go_etcd_io/etcd/api/v3/etcdserverpb/`).

- **Source:** etcd at our pin, `3a704941088113dcbdc130ea3df8e3058c868319` (`etc/goose.py`, project `etcd`), with the
  protobuf-go of that commit's `go.mod`, `google.golang.org/protobuf v1.36.12`. Go 1.27.3.
- **Run (2026-12-23):** put `irrstr_test.go.txt` at `server/irrstrtest/irrstr_test.go` in a checkout of that commit, then in
  `server/`: `GOTOOLCHAIN=go1.27.3 go test -race -v ./irrstrtest/`. Output: `out.txt`, all four tests pass, no race.
- **`TestReturns`:** 642 requests, encoded and decoded, `String()` of the request and of its header returns.
- **`TestExcluded`:** what the premises exclude does panic (malformed unknown fields).
- **`TestReadsOnly`:** concurrent `String()` calls on one shared request, under the race detector.
- **`TestNilMembers`:** nil members inside a request do not panic in these two methods.

The first run was on another checkout whose `api/`, `server/etcdserver/txn` and `server/etcdserver/apply` are identical to
the pin's (`diff -rq`, 2026-12-23).
