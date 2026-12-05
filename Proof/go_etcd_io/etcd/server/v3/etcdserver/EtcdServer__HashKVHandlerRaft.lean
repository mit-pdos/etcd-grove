/-
`EtcdServer.HashKVHandler`'s `/members/hashkv` route at the raft network's protocol: a DRAFT interim
trust-boundary axiom (#85 S6, h33, 2026-12-05; coordinator-E's ruling (ii), #85 7429507165). Not linked: no `Link`
or result reaches it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HashKVHandlerRaft

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The peer mux's `/members/hashkv` route on a member's peer address** (DRAFT interim trust boundary, #85 S6).

*What it asserts of the Go code* (etcd fork `upamanyus/etcd` at `d60ae05`, `server/`): `s.HashKVHandler()`
(`etcdserver/corrupt.go:518-520`), at a server whose `lg` field holds a zap logger (read under `lgMu`, a reader
slot lent and given back) and whose `cluster` and `kv` fields are read-only, the latter the mvcc store `γ`
(`hkvSrvOk`), returns a non-nil `*hashKVHandler` (`handlerRegOk`); and its `ServeHTTP` (`corrupt.go:522-581`), for
every request to `pa` the peer mux routes to `/members/hashkv`, on a network whose protocol at `pa` is
`raftProto (netRh γn)`, with a level-0 token and a reader token of the store lent, returns (no panic, no stuck thread,
no goroutine left), gives both back and commits the writer with an answer `raftProto` admits: `405` (not a `GET`),
`400` (a body read or `json.Unmarshal` error, or `HashByRev`'s `ErrCompacted`/`ErrFutureRev`), `412` (an
`X-Etcd-Cluster-ID` other than the cluster's) or `200` with the marshalled `HashKVResponse`.

*Why it is true.* It is `EtcdServer.HashKVHandler.spec` at the raft network (`hkvProtoOk_raft`), which is proved
(`EtcdServer.HashKVHandler.wp_proof`, `hashKVHandler.ServeHTTP.wp_proof`, over proved or reviewed callee specs) but
for one callee, `mvcc.store.hashByRev.spec` (`storage/mvcc/kvstore.go:167-195`), reached through
`hashStorage.HashByRev` (proved, `hash.go:140-155`). `hashByRev` holds `s.mu.RLock()` and `s.revMu.RLock()` (the
token's slots), returns `ErrCompacted` or `ErrFutureRev` for a positive revision outside
`[compactMainRev, currentRev]`, takes `s.kvindex.Keep(rev)` (no panic at any `rev`, negative included: the index's
`keep` walks generations by comparison) and hashes the `Key` bucket under the backend read transaction's lock
(`unsafeHashByRev`, `hash.go:34-41`): `kvHasher.WriteKeyValue` decodes each key with `BytesToRev`, which panics on a
key that is not 17 or 18 bytes, has no `_` separator or a negative revision (`revision.go:98-110`). Every key etcd
puts in that bucket is `RevToBytes`/`BucketKeyToBytes` of a revision `≥ 0` (the store's writes, compaction's
deletes; a snapshot's backend was written by etcd the same way), so none panics; the proof is blocked only by the
backend model, which does not track that every `Key`-bucket key is well formed (#85 7429265828). The `+1` of
`rev + 1` cannot overflow (a `rev` above `currentRev` returned `ErrFutureRev`). The backend is open while the request
holds the store token: `EtcdServer.Cleanup.spec`, the only close of the server's backend, takes every token of the
store and returns none (see `versionHandler.wp_proofRaft`).

*What it replaces.* The callee hypothesis `mvcc.store.hashByRev.spec` (the sealed `mvcc.api.hashByRev.law`) of the
proved route, by the route's own statement at one network; implied by `EtcdServer.HashKVHandler.spec`
(`EtcdServer.HashKVHandler.specRaft_of_spec`). Carved out of `etcd_dist.NewPeerHandler_dist.wp_proof` (its
`/members/hashkv` route). The smaller alternative is an axiom of `store.hashByRev.spec` itself (true of Go by the
argument above), which would make the proved route a linked result.

*What retires it.* `store.hashByRev`'s proof (the read transactions' walk of the `Key` bucket, `keyForEach`, and
the backend model's well-formed `Key`-bucket keys), then the route's proofs linked. -/
axiom EtcdServer.HashKVHandler.wp_proofRaft : EtcdServer.HashKVHandler.specRaft (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
