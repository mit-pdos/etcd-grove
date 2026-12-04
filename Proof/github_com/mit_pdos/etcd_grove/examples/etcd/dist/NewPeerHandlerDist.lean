/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler` on a member machine: an interim trust-boundary axiom (`notes/etcd-dist-plan.md`,
"Interim transport").
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewPeerHandlerDist

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **`etcdhttp.NewPeerHandler(lg, s)` on a started member** (interim trust boundary). What it asserts of etcd
v3.6's `NewPeerHandler` (`etcdhttp/peer.go`): it returns (no panic, no stuck thread, no thread started) an
`http.Handler` `h` of the member's peer address `pa` over the raft network's protocol (`http.handlerOk (raftHttpNet
(netRh γn)) pa (peerReqRes γn τ) h`; #84 S4 track B, 2026-12-04: until then the opaque `peerHandlerOf h s`): every answer
it writes keeps `raftProto`, and serving every request `raftProto` admits keeps the member's invariants (the spec's
docstring says why each path does). **Known gap** (#85 7397578144, `notes/axiom-review/peerserve-promote-confid.md`):
the promote handler's conf-change proposal (a nonzero id, a waiter) is not admitted by the KV invariant's
`entryShape`/`entryWaitOk`, so this statement is not yet true of Go for a promote request (`POST
/members/promote/<voter id>`, which any program may send: `promoteHTTPOk`) reaching the leader; Upamanyu decides
between proving it (membership M7) and keeping promotions off peer addresses (the gap `PeerServe_dist.wp_proof`'s
axiom carried until then).

Why it is true: `NewPeerHandler` is `newPeerHandler(lg, s, s.RaftHandler(), s.LeaseHandler(), s.HashKVHandler(),
s.DowngradeEnabledHandler())`, which reads fields `NewServer` set and no thread writes afterwards (the transport's,
`srvNetMember`; the lessor, the KV, the cluster: `isServerReqM`'s server), allocates the handlers and an
`http.ServeMux`, and registers fixed patterns (`/`, `/raft`, `/raft/`, `/members`, `/members/promote/`,
`/leases`, `/leases/internal`, `/members/hashkv`, `/downgrade/enabled`, `/version`): distinct patterns, so
`ServeMux.Handle` does not panic. Nothing is served yet.

Retired by the translation of `etcdhttp` (names only today) and its proof over S5's mux. -/
axiom NewPeerHandler_dist.wp_proof : NewPeerHandler_dist.spec (GF := GF) (hG := hG)

end proof

end etcd_dist
end EtcdGrove
end Perennial

end
