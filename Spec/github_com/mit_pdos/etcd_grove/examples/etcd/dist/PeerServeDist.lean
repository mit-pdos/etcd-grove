/- Lean-first (no Rocq counterpart).

`http.Serve(pl, h)` of etcd's peer handler on a member machine's peer listener (interim trust boundary until phase 7
S5 across machines; `notes/etcd-dist-plan.md`, "Interim transport"): `examples/etcd/dist/server`'s
`go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))` after `s.Start()`. The axiom is
`Proof/.../etcd/dist/PeerServeDist.lean`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplyAll
public import Proof.net.InvNet
public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvPeerHandler

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`http.Serve(pl, h)` of etcd's peer handler at the member's peer address** (see the file header): `pa`'s HTTP
protocol the raft protocol of `s`'s network `γn` (`httpProtoAtG pa (raftProto (netRh γn))`, the start's; #84 S4,
2026-12-04, the minimal change for the start's new fact, track A restates this spec: until then `httpAddrAt γ id pa`,
the opaque `httpPeerSvc γ.cl id`), at a `γ` whose network payload is `s`'s (`γn.N = srvNet γ`), `pl` a listener open
at `pa` (`netListenerOpen`, from `net.Listen` through `listen_au` over `httpProtoAtG`'s `addrProto`), `h` etcd's peer handler of `s` (`peerHandlerOf`), `s` started
(`isServerReqM`) and member `id` of its network (`srvNetMember`), with the handler's per-request resources
(`httpProcSlots` of `srvServeRes`, `NewServer_dist`'s post, as the in-process `http.Serve_ok` takes them). -/
abbrev PeerServe_dist.spec : Prop :=
  ∀ [π : NetProtoGS] (pl h : GoInterface) (pa : GoString) (s : Loc) (γn : NetNames GF) (id : w64)
    (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames) (γ : SrvRaft),
  -- the member's network is its cluster's (`NewServer_dist`'s post)
  γn.N = srvNet γ →
  -- `pa` is the member's own peer address (its directory entry; review of 2026-11-24)
  go!"http://" ++ pa ∈ γn.dir id →
  {{ http.httpProtoAtG (Gg := hG.goose_globalGS) pa (raftProto (netRh γn)) ∗ netListenerOpen pl pa ∗ peerHandlerOf h s ∗
      srvNetMember γn s id τ ∗ isServerReqM on s E ρ ∗
      ([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ) }}
    (App (App (Val (@! _root_.Perennial.net.http.Serve)) (Val #pl)) (Val #h))
  {{ (err : GoInterface), RET #err; True }}

/-- **`http.Serve(pl, h)` of a member's peer handler at its peer address, over the address's HTTP protocol** (#84
track A, 2026-12-04, `notes/net-http-multimachine-axioms.md` §1.7; a theorem, `PeerServe_dist.wp_proofG`, from
`http.Serve_ok`): `pa`'s HTTP protocol is the raft network's (`httpProtoAtG pa (raftProto (netRh γn))`, global, what the
distributed start sets for every peer address of the cluster's one `γn`), `pl` a listener open at `pa`, `h` a handler
of `pa` over that protocol lending each request `peerReqRes γn τ` (`NewPeerHandler_dist.specH`'s post), with
`httpProcSlots` copies of it. It replaces `PeerServe_dist.spec` (its axiom, over the opaque `httpPeerSvc` and
`peerHandlerOf`) once the start gives `httpProtoAtG` (track B). -/
abbrev PeerServe_dist.specG : Prop :=
  ∀ (pl h : GoInterface) (pa : GoString) (γn : NetNames GF) (τ : SrvTr GF),
  {{ http.httpProtoAtG (Gg := hG.goose_globalGS) pa (raftProto (netRh γn)) ∗ netListenerOpen pl pa ∗
      http.handlerOk (raftHttpNet (netRh γn)) pa (peerReqRes γn τ) h ∗
      ([∗list] _x ∈ List.replicate http.httpProcSlots (), peerReqRes γn τ) }}
    (App (App (Val (@! _root_.Perennial.net.http.Serve)) (Val #pl)) (Val #h))
  {{ (err : GoInterface), RET #err; True }}

end spec

end etcd_dist
end EtcdGrove
end Perennial

end
