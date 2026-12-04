/- Lean-first (no Rocq counterpart).

`etcdhttp.NewPeerHandler(lg, s)` on a member machine of a distributed deployment (interim trust boundary until
phase 7 S5 and the translation of `etcdhttp`; `notes/etcd-dist-plan.md`, "Interim transport"): on a started member
(`isServerReqM`, `Start`'s post) of its network (`srvNetMember`, `NewServer_dist`'s post), it returns etcd's peer
handler of `s` (`peerHandlerOf h s`), what `PeerServe_dist` serves. The axiom is
`Proof/.../etcd/dist/NewPeerHandlerDist.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Spec.go_uber_org.zap.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvPeerHandler
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. `s` is passed as etcd's `ServerPeerV2` interface (the `*EtcdServer`). -/
abbrev NewPeerHandler_dist.spec : Prop :=
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF)
    (ρ : ReqNames),
  {{ zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h; peerHandlerOf h s }}

/-- **`NewPeerHandler`'s restated statement** (#84 track A, 2026-12-04, `notes/net-http-multimachine-axioms.md`
§1.7, approved by Upamanyu, #84 7396694380): on a started member `id` of the network `γn` (`srvNetMember`,
`isServerReqM`) whose peer address is `pa` (its directory entry), the handler returned is a handler of `pa` over the
raft network's protocol (`http.handlerOk (raftHttpNet (netRh γn))`), lending each request `peerReqRes γn τ`. Stronger
than `NewPeerHandler_dist.spec` (whose post is the opaque `peerHandlerOf`, which only `PeerServe_dist`'s axiom reads):
it says every answer of etcd's peer handler keeps `raftProto`, and that serving every request `raftProto` admits
keeps the member's invariants. The answers keep `raftProto` in Go: its `200` clause is only for stream `GET`s (#84
O-4); the `/members` clause (O-2) is met by `peerMembersHandler`'s JSON of `cluster.Members()` (never a nil element)
and, at any other path, by Go's `404` body (the mux's `/` pattern is `http.NotFound`); no peer handler answers `410`;
the raft paths' answers are rafthttp's, proved. **Known gap** (#85 7397578144,
`notes/axiom-review/peerserve-promote-confid.md`): the promote handler's conf-change proposal (a nonzero id, a
waiter) is not admitted by the KV invariant's `entryShape`/`entryWaitOk`, so this statement is not yet true of Go for
a promote request (`POST /members/promote/<voter id>`, which any program may send: `promoteHTTPOk`) reaching the
leader; Upamanyu decides between proving it (membership M7) and keeping promotions off peer addresses. The axiom
takes this statement when its callers switch to `PeerServe_dist.specG` (track B: the start's `httpProtoAtG`); #85
proves it. -/
abbrev NewPeerHandler_dist.specH : Prop :=
  ∀ (lg s : Loc) (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString),
  go!"http://" ++ pa ∈ γn.dir id →
  {{ zapLoggerOk lg ∗ srvNetMember γn s id τ ∗ isServerReqM on s E ρ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.NewPeerHandler)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType EtcdServer.ty) #s : GoInterface)))
  {{ (h : GoInterface), RET #h; http.handlerOk (raftHttpNet (netRh γn)) pa (peerReqRes γn τ) h }}

end spec

end etcd_dist
end EtcdGrove
end Perennial

end
