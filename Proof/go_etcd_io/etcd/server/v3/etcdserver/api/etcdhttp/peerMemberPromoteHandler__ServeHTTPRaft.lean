/-
The promote handler's `ServeHTTP` at the raft network's protocol: an interim trust-boundary axiom (#85 S5, h33,
2026-12-05; coordinator-E's ruling (c), #85 7429507165; approved #85 7431609045). Not linked: no `Link` or result reaches it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler__ServeHTTPRaft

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

/-- **The promote handler on a started member's peer address** (interim trust boundary, #85 S5; reviewed:
`notes/axiom-review/peer-promote-s5.md`, survives beyond the recorded gap; approved #85 7431609045).

*What it asserts of the Go code* (etcd fork `upamanyus/etcd` at `d60ae05`, `server/`):
`(*peerMemberPromoteHandler).ServeHTTP(w, r)` (`etcdserver/api/etcdhttp/peer.go:125-174`), of a handler whose
`server` is the started member `sp` (`isServerReqM`) of the network `γn` (`srvNetMember`, its transport `τ`), whose
`cluster` is `sp`'s cluster `cl` and whose `lg` is a zap logger (as `newPeerMemberPromoteHandler(lg, s)` builds it,
`peer.go:94-100`), for every request to the member's peer address `pa` that the peer mux routes to
`/members/promote/`, on the raft network's protocol (`raftProto (netRh γn)`, its request admitted, `□ req`), with
`peerReqRes γn τ` lent: does not get stuck, and when it returns (normally, or with a panic value: the post's
`http.handlerDone` admits a panic, which `http.Serve` recovers, so the axiom does **not** claim the absence of a panic)
it gives `peerReqRes γn τ` back and gives the writer back, either uncommitted (only on a panic) or committed with an
answer `raftProto` admits (the handler's `405`, `400`, `404`, `412`, `500` (`writeError`'s default) or `200`, with
`Allow`, `X-Etcd-Cluster-Id`, `Content-Type`: none of `raftProto`'s `403`/`410`, no `X-Server-Version`, not at
`/members` or a raft path), and keeps the member's invariants, which `srvNetMember` and `isServerReqM` hold, while it
proposes the promotion (`s.PromoteMember(ctx, id)`: on the leader `isLearnerReady`, `mayPromoteMember` and
`configure` of an `AddNode` with `IsPromote`; on a follower the forward to the leader's peer URLs).

**Known gap: not claimed true of Go for a promotion of an id the leader's raft tracks reaching the leader** (#85 7397578144,
`notes/axiom-review/peerserve-promote-confid.md`). On the leader, for an id its raft tracks (equivalently, while membership is
all-voter, a voter's), `configure` proposes the
conf change with a nonzero id (`cc.Id = s.reqIDGen.Next()`, `server.go:1794`) and registers a waiter at it
(`server.go:1795`), but the KV invariant held by `isServerReqM` admits a committed conf change only at id `0`
(`entryShape`, `WorkloadDefs.lean`) with no waiter (`entryWaitOk`'s `reqWaitNone`, `InvRequest.lean`): so a
`POST /members/promote/<id>` of such an id (which any program may send to a peer URL: `promoteHTTPOk`, `RenewHTTP`'s URLs)
reaching the leader commits an entry the invariant excludes. No Go panic follows (the review's "Effect"). This is the
gap `etcd_dist.NewPeerHandler_dist.wp_proof` documents today; Upamanyu chose to keep promotions off peer addresses
and record it (#85 7398355843). Nothing beyond the whole-handler axiom's claim for this route is claimed: the same
member facts, the same per-request resource, one route of the same handler.

*What it replaces.* The promote route's part of `etcd_dist.NewPeerHandler_dist.wp_proof` (the whole peer mux), which
the assembly of `NewPeerHandler_dist`'s proof retires: the assembly meets the route's obligation
(`etcdhttp.promoteRouteOk`, lending `peerReqRes γn τ` from the mux's per-request resource) from this axiom
(`etcdhttp.promoteRouteOk_of_specRaft`).

*What retires it.* (a) `raftProto.req` excluding the promote prefix (#84's design, with the peer URLs' shape
invariant), after which `etcdhttp.promoteRouteOk_of_excluded` meets the obligation with no statement of the handler;
or (b) the handler's proof (membership M7, `notes/membership-plan.md`), which needs the conf-change cases of
`entryShape`/`entryWaitOk` and closes the gap. -/
axiom etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft :
  etcdhttp.peerMemberPromoteHandler.ServeHTTP.specRaft (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
