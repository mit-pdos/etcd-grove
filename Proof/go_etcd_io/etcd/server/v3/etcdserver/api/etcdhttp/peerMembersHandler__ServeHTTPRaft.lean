/-
The members handler's `ServeHTTP` at the raft network's protocol: a DRAFT interim trust-boundary axiom (#85 S6, h33,
2026-12-05; coordinator-E's ruling (ii), #85 7429507165). Not linked: no `Link` or result reaches it. To drop once
`peermembers/2026-12-04` (the handler's proof) lands.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler__ServeHTTPRaft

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

/-- **The peer mux's `/members` route** (DRAFT interim trust boundary, #85 S6; to drop once `peermembers` lands).

*What it asserts of the Go code* (etcd fork `upamanyus/etcd` at `d60ae05`, `server/`):
`(*peerMembersHandler).ServeHTTP(w, r)` (`etcdserver/api/etcdhttp/peer.go:108-123`), of a handler whose `cluster` is
the `*membership.RaftCluster` `cl` (its mutex guarding its lock invariant at some side condition, `isRaftClusterG`;
its id `cid`, read-only, `clusterCid`) and whose `lg` is a zap logger, for every request to `pa` the peer mux routes
to `/members`, on the raft network's protocol (`raftProto (netRh γn)`), with any `Rs` lent: returns (no panic, no
stuck thread, no goroutine left), gives `Rs` back and commits the writer with an answer `raftProto` admits.

*Why it is true.* A request that is not a `GET` gets `allowMethod`'s `405` (`utils.go:28-35`, `Allow: GET`), which
`raftProto`'s `/members` clause (about `GET`s) does not constrain. A `GET` routed to the exact pattern `/members` has
that path (so the `400` "bad path" branch is not taken); the handler sets `X-Etcd-Cluster-Id` from `ID()` (the
read-only `cid`, `cluster.go:121`), takes `Members()` (`cluster.go:123-131`: under the cluster's mutex, a sorted slice
of clones of the members map's values, none `nil`) and writes `json.NewEncoder(w).Encode(ms)`: a JSON array of the
members' encodings and a newline, which meets the clause's `membersBodyOk` (an array) and `membersElemsOk` (no
`null` element; `examples/axiomcx/membersnostuck`, `notes/axiom-review/raftproto-members-elemsok.md`). An `Encode`
error (a failed write) is logged on `h.lg` and the handler returns. No header is `X-Server-Version`; no `403`/`410`.
The handler takes no per-request resource: `Members()` takes a `sync.Mutex`, not reader slots. Proved but for the
landing (branch `peermembers/2026-12-04`, `peerMembersHandler.ServeHTTP.wp_proof` at `rcClusterOk`, whose
`peerMembersProtoOk` `raftProto` meets once narrowed, `notes/newpeerhandler-assembly.md` §1).

*What it replaces.* The `/members` route of `etcd_dist.NewPeerHandler_dist.wp_proof`, by the route's statement at
one network. Consumed through `etcdhttp.membersRouteOk` (`etcdhttp.membersRouteOk_of_specRaft`).

*What retires it.* `peermembers/2026-12-04` landing with `peerMembersProtoOk_raft`, after which the obligation is
met by the handler's proof. -/
axiom etcdhttp.peerMembersHandler.ServeHTTP.wp_proofRaft :
  etcdhttp.peerMembersHandler.ServeHTTP.specRaft (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
