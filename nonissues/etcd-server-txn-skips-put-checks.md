---
upstream: none
checked: 2026-12-06
links:
blocks-proof: no
---
# etcdserver: the exported `(*EtcdServer).Txn` proposes a put with `IgnoreLease` and a lease, which the gRPC handler refuses

`(*EtcdServer).Txn` (`server/etcdserver/v3_server.go`) proposes whatever request it is given; the request checks
(`checkTxnRequest` → `checkPutRequest`, which refuses `IgnoreLease && Lease != 0` with `ErrGRPCLeaseProvided`) run only in
the gRPC handler `kvServer.Txn` (`server/etcdserver/api/v3rpc/key.go`). An embedder calling `EtcdServer.Txn` directly with
such a put gets it proposed and applied: with an existing lease the key keeps its own lease (the wire lease is ignored),
with a missing lease the apply fails with `lease not found` (measured at the fork `a86c6b48653c`, go1.27.3:
`TestBypassControl` in `notes/axiom-review/p5-keeplease-c2-gotest/`).

**Why not an issue:** a precondition etcd meets: its only caller of `EtcdServer.Txn` is the handler, which checks first
(every client path, the in-process adapter and the gateway included, goes through it); the method's doc does not state it.

## Proof

no: `EtcdServer.Txn.spec`'s pre takes `txn.txnRequestIs` with `putWireOk` (kvscw P5), which the handler's proof discharges
from its check; a direct caller would have to prove it, as Go needs.
