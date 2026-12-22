# `DeleteRangeRequest.String.implOk`, `loggablePutRequest.String.implOk`, and `txnRequestStringer.String.implOk`'s premise (2026-12-22)

Author's review (branch `p2-as-stats/2026-12-22`), not an independent one. They replace the axiom
`v3rpc.logUnaryRequestStats.implOk`: `logUnaryRequestStats`, `logGenericRequestStats` and `logExpensiveRequestStats`
(etcd `server/etcdserver/api/v3rpc/interceptor.go`) are proved over their bodies, and these are the calls left at the
boundary. The old axiom gave the function no ownership of `req`/`resp`, which its body reads (ledger, 2026-12-22).

| axiom | pre | post | Go |
|---|---|---|---|
| `DeleteRangeRequest.String.implOk` (new) | `EtcdPb.delRangeReqRoC r c` | some string | `api/etcdserverpb/rpc.pb.go:937`, `protoimpl.X.MessageStringOf`: protobuf-go v1.36.12 `internal/impl/api_export.go:175-177`, `encoding/prototext/encode.go:92-101` |
| `loggablePutRequest.String.implOk` (new) | `p ↦□ v`, `v.Key' ↦*□ k` | some string | `api/etcdserverpb/raft_internal_stringer.go:182`, `proto.CompactTextString`: golang/protobuf v1.5.4 `proto/text_encode.go:43-46,106` |
| `txnRequestStringer.String.implOk` (premise weakened) | `txn.txnRequestIs0` for `txn.txnRequestIs` | unchanged | `raft_internal_stringer.go:85-113` |

Each has a model witness (`*_witness`: the body returning `""`), so each alone is consistent; what follows is about truth.

- **A nil receiver.** `delRangeReqRoC` and `txnRequestIs0` say the pointer is not nil; `p ↦□ v` of a struct does too.
- **Malformed unknown fields** (F7, `warn-request-size-frame.md`: prototext's `marshalUnknown` panics on them).
  `delRangeReqRoC` has `ufWire delRangeReqSchema c.uf`, so the new axiom excludes them. `loggablePutRequest` has no
  unknown-field storage.
- **Concurrent writes.** Every visible field and the key's bytes are `↦□`; the hidden cells are in protobuf's
  invariant (`pbMsg`), written atomically. The legacy wrapper's type information is in protobuf's own `sync.Map`.
- **`txnRequestIs0`** drops only that a put does not set `IgnoreLease` with a lease (`putWireOk`).
  The stringer prints both fields and compares neither.

**Open, and older than this branch: F7's hole in two axioms this function also reaches.** `RangeRequest.String.implOk`
(pre `txn.rangeRequestIs`) and `txnRequestStringer.String.implOk` (pre `txnRequestIs`, now `txnRequestIs0`) say nothing
of `unknownFields`: a `RangeRequest`, or a transaction's `Compare` or `RequestOp`, with the unknown bytes `{0x80}` meets
the premise, and prototext panics on it (found by reading; the panic itself is tested, `unknown_test.go` in
`nonissues/etcd-internal-raft-stringer-nil-nested/`; not rerun for these two entry points). Not an etcd bug: the decoder
validates unknown fields. `logUnaryRequestStats` holds `rangeReqRoC`/`txnReqRoC`, which have `ufWire` at every level, but
the other callers (`txn.WarnOfExpensiveReadOnly{Range,Txn}Request`, from `EtcdServer.Range`/`Txn`) do not. Fix, not
done here: take the `RoC` form in both and carry it through the server's `Range`/`Txn` premises.
