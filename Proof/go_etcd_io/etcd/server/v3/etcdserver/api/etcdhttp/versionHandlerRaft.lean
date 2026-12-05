/-
`etcdhttp.versionHandler`'s `/version` route at the raft network's protocol: an interim trust-boundary axiom
(#85 S6, h33, 2026-12-05; coordinator-E's ruling (ii), #85 7429507165; approved #85 7431609045). Not linked: no `Link` or result reaches it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandlerRaft

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **The peer mux's `/version` route on a member's peer address** (interim trust boundary, #85 S6; reviewed:
`notes/axiom-review/peer-routes-s6.md`, T1, survives; approved #85 7431609045).

*What it asserts of the Go code* (etcd fork `upamanyus/etcd` at `d60ae05`, `server/`): `versionHandler(s,
serveVersion)` (`etcdserver/api/etcdhttp/version.go:34-47`), at `s` the `*EtcdServer` `sp` whose `cluster` field
is read-only with a monotone version (`verSrvOk`), whose `lg` field holds a zap logger, and whose `kv` field holds the
mvcc store of names `γ` (`verStoreOk`), returns a non-nil function `f`; and every call `f(w, r)` the peer mux makes
for a request to `pa` that it routes to `/version`, on a network whose protocol at `pa` is `raftProto (netRh γn)`,
with a reader slot of `sp.bemu` and a reader token of the store `γ` lent for the call (under a later, as
`iprop(▷ (srvBemuReader sp ∗ mvccReaders γ 1))`: #85 h39, 2026-12-05, coordinator-E #85 7432141209; the review's
addendum, `notes/axiom-review/peer-routes-s6.md`, 2026-12-05, survives: `mvccReaders` is timeless, so the handler holds
the token before it executes anything, and the `bemu` slot is used many steps after the call's first step), returns (no panic, no stuck
thread, no goroutine left), gives both back and commits the writer with an answer `raftProto` admits: `405`
(`allowMethod`, `utils.go:28-35`, `Allow: GET`) or the versions' JSON (`serveVersion`, `version.go:49-65`,
`Content-Type`).

*Why it is true.* `f` reads `s.ClusterVersion()` (`server.go:2228-2233`: the cluster's `Version()`, under the
cluster's lock) and `s.StorageVersion()` (`server.go:2235-2246`), formats them and calls `serveVersion`, whose
`json.Marshal` of a `version.Versions` cannot fail. `StorageVersion` holds `s.bemu.RLock()` and runs
`schema.DetectSchemaVersion` (`storage/schema/schema.go:85-108`) on `s.be.ReadTx()`: it reads `meta/storageVersion`
(a parse failure is `nil`, `version.go:34-44`) and else `meta/consistent_index` and `meta/term`
(`cindex.go:39-51`), decoded by `binary.BigEndian.Uint64`, which panics on a value shorter than 8 bytes. Etcd writes
the two keys only as 8-byte big-endian values (`UnsafeUpdateConsistentIndex`'s `PutUint64`) and a snapshot's backend
holds them as etcd wrote them (`snap_create` takes `metaIs`); a started member's backend was opened with them
well-formed (its boot read them, as `bootstrapBackend.metaSnap.law`'s argument says). On an error it logs on `s.lg`
(`zapLoggerOk`) and returns `nil` (`"unknown"`). The read lock excludes `applySnapshot`'s swap
(`server.go:1072-1116`: `s.bemu.Lock()` is held from before the store's restore to `s.be = newbe`; the old backend
is closed after `Unlock`, by which time no `bemu` reader is inside), so the backend read is the current one, open.
The one case where it is not is **after `s.Cleanup()`** (`server.go:948-968`), which closes `s.be` under
`s.bemu.Lock()` and leaves it closed: a later `StorageVersion` reaches bbolt's `Tx.Bucket` on the closed backend's
nil transaction and panics (etcd-io/etcd#22189, `issues/etcd-read-after-backend-close-panic.md`; the fork lacks the
second part of its fix, etcd-io/etcd#22190; `notes/version-handler-bemu.md`, item (1)(b)). **The precondition
excludes that case by what each request borrows**: the reader token `mvcc.api.mvccReaders γ 1` of `sp`'s store
(which the code does not read). `EtcdServer.Cleanup.spec` takes all `mvccReaderN` of the store's tokens (through
the same `kv` field) and returns none, and no specification produces a store token beyond the `mvccReaderN` that
`New`/`NewStore` give (they are sealed, `mvccReaders_split.law` only splits and joins them), so while a request
holds one no `Cleanup` of `sp` has run or can run. In the deployments that serve the peer mux the token is the
gRPC run pool's item (`srvRunPool`, `mvccReaders E.γ 1 ∗ srvReadReader ∗ srvBemuReader`), borrowed for the
request: the pool has no reclaim, so a served member's store tokens never reach its stop (`GracefulStop_dist.spec`'s
header; ledger 2026-12-05, S3). Concurrent `RLock`s of `s.bemu` and of the backend's read transaction's lock stay
below Go's `rwmutexMaxReaders` (`2^30`): each is held by a goroutine, and the deployment's goroutines are its threads
(`threadBound ≤ 2^28`) and `http.Serve`'s handler goroutines (at most `httpProcSlots = 2^29` at once). This bound is
the docstring's count, not a premise: unlike the `/members/hashkv` route's proofs, which take `ThreadBoundLe GF
(2 ^ 30)`, this axiom names no `ThreadBoundLe` (a low-priority note of its review, A5); not a soundness issue, since
exceeding it would need about `2^30` live goroutines.

*What it replaces.* The callee hypothesis `EtcdServer.StorageVersion.spec` of the proved `versionHandler.spec`, which
is false after `Cleanup` and is not to be assumed; implied by `versionHandler.spec`
(`versionHandler.specRaft_of_spec`), so it is a weakening of what that proof would give: one network, and the
extra token. Carved out of `etcd_dist.NewPeerHandler_dist.wp_proof`, the whole-handler axiom (its `/version` route).

*What retires it.* The backend model's well-formed hook values (`notes/version-handler-bemu.md`, (2b)) and item (1)
(the reader slot, and `bemuP`'s closed case holding the witness that every reader slot was gathered), after which
`StorageVersion` and `versionHandler` are proved and linked (`verRouteOk_of_spec`). -/
axiom etcdhttp.versionHandler.wp_proofRaft : etcdhttp.versionHandler.specRaft (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
