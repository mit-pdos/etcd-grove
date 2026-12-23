---
upstream: none
checked: 2026-12-22
links: []
blocks-proof: no
---

# etcd: a request with malformed unknown fields, passed in process, panics the server

`EtcdServer.Put`, called in process on a `PutRequest` whose protobuf unknown fields are not valid wire format
(`r.ProtoReflect().SetUnknown([]byte{0x80})`), is proposed as it is: `proto.Marshal` copies unknown fields verbatim. The entry commits, and
applying it panics (`pbutil.MustUnmarshalMessage`: `unmarshal should never fail`), again after each restart. `EtcdServer.Range` and a
read-only `EtcdServer.Txn` panic when they are slow enough to be logged: `RangeRequest.String()` and `NewLoggableTxnRequest(r).String()` format
the unknown fields, and protobuf-go's `marshalUnknown` panics on malformed ones (`server/etcdserver/txn/util.go`).

**Why not an issue:** a precondition etcd meets. A request from a client is decoded by gRPC, which refuses malformed unknown fields before any
handler runs (tested), and etcd's own in-process requests set none. Only a program embedding the server that sets them itself reaches this. The
methods do not document it.

Reproduction: `TestServer`, `TestWrite` and `TestWire` of
[`strfix_test.go.txt`](../notes/axiom-review/string-unknown-fields-gotest/strfix_test.go.txt), in `server/strfixtest` at the goosed fork's pin
`upamanyus/etcd@a6650bcb1`, go1.27.3 (not run on upstream's `main`).

## Proof

The specs of `EtcdServer.Put`, `DeleteRange` and `Txn` state the precondition (`putReqMarshalOk`, `delRangeReqMarshalOk`, `txnReqFrozen`; #91), and since
2026-12-23 so does the axiom of the transaction's stringer. `EtcdServer.Range`'s does not yet: branch `p2-as-strfix/2026-12-22`, which awaits a sign-off.
`notes/axiom-review/string-unknown-fields.md`, `notes/specs-only/ledger.md` (2026-12-23).
