---
upstream: none
checked: 2026-12-05
links: []
blocks-proof: no
---

# etcd: `InternalRaftStringer.String` panics on a request with a nil nested message

`etcdserverpb.InternalRaftStringer` is exported, and its `String()` (`api/etcdserverpb/raft_internal_stringer.go:30-73`)
walks the wrapped `InternalRaftRequest`'s nested messages, dereferencing each element of a transaction's
`Compare`/`Success`/`Failure` and each oneof payload without a nil check (`requestOpStringer.String`, `:122`:
`as.Op.Request`; `NewLoggablePutRequest`, `:172`: `request.Key`; the compare's value, `:149`: `cv.Value`). A request
with a nil element (`Success: []*RequestOp{nil}`), a oneof wrapper with a nil payload
(`&RequestOp_RequestPut{}`) or a typed-nil oneof (`(*Compare_Value)(nil)`) panics with a nil dereference. The
server's warnings `txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` (`server/etcdserver/txn/util.go:29-53`) build
the string eagerly (argument evaluation, `:49`, `:98`), so they panic on such a request whatever the logger.

**Why not an issue:** a precondition etcd meets. The only caller is the apply thread's `uberApplier.dispatch`
(`apply/uber_applier.go:94-103`), on a request decoded from a raft entry; protobuf's `Unmarshal` never yields a
nil element of a repeated message field, a oneof wrapper with a nil payload, or a typed-nil oneof. Neither the type
nor `String()` documents that the request must be such a decoded one.

Reproduction (found by the non-author review of the warnings' trust-boundary axioms, #81 F5, grpc lead 9 s9v,
2026-12-05): [`etcd-internal-raft-stringer-nil-nested/stringer_test.go`](etcd-internal-raft-stringer-nil-nested/stringer_test.go),
copied into `server/etcdserver/txn` at the goosed fork's pin `upamanyus/etcd@d60ae0595`, go1.27.3, each test run
alone: `TestWarnFailedNilOp`, `TestWarnFailedNilPut`, `TestWarnFailedNilCompareValue`, `TestWarnExpensiveNilOp`
panic (nil dereference at `raft_internal_stringer.go:122`, `:172`, `:149`, `:122`); the control `TestWarnFailedOk`
passes.

```
--- FAIL: TestWarnFailedNilOp (0.00s)
panic: runtime error: invalid memory address or nil pointer dereference [recovered, repanicked]
go.etcd.io/etcd/api/v3/etcdserverpb.(*requestOpStringer).String(...)
	api/etcdserverpb/raft_internal_stringer.go:122 +0x15
go.etcd.io/etcd/api/v3/etcdserverpb.(*txnRequestStringer).String(...)
	api/etcdserverpb/raft_internal_stringer.go:98 +0x3ed
go.etcd.io/etcd/api/v3/etcdserverpb.(*InternalRaftStringer).String(...)
	api/etcdserverpb/raft_internal_stringer.go:67 +0xb4
go.etcd.io/etcd/server/v3/etcdserver/txn.WarnOfFailedRequest(...)
	server/etcdserver/txn/util.go:49 +0x154
```

## Proof

no: the warnings' trust-boundary specs (`Spec/go_etcd_io/etcd/server/v3/etcdserver/txn/WarnOf{Expensive,Failed}Request.lean`)
take the request decoded and read-only (`∃ rq, apply.internalRaftRequestIs p rq`), which `dispatch` holds of its
request (`irrWrapperIs`); until 2026-12-05 they asked only `p ≠ null`, which made both false
(`notes/axiom-review/warn-fix-review.md`, `notes/axiom-review/warn-request-size-frame.md`, F5).
