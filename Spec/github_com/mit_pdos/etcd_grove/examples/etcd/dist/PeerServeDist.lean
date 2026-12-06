/- Lean-first (no Rocq counterpart).

`http.Serve(pl, h)` of etcd's peer handler on a member machine's peer listener: `examples/etcd/dist/server`'s
`go http.Serve(pl, etcdhttp.NewPeerHandler(lg, s))` after `s.Start()`. A theorem, `PeerServe_dist.wp_proofG`
(`Proof/.../etcd/dist/PeerServeDist.lean`; #84, 2026-12-04: until then an interim axiom).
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

/-- **`http.Serve(pl, h)` of a member's peer handler at its peer address, over the address's HTTP protocol** (#84
track A, 2026-12-04, `notes/net-http-multimachine-axioms.md` §1.7; a theorem, `PeerServe_dist.wp_proofG`, from
`http.Serve_ok`): `pa`'s HTTP protocol is the raft network's (`httpProtoAtG pa (raftProto (netRh γn))`, global, what the
distributed start sets for every peer address of the cluster's one `γn`), `pl` a listener open at `pa`, `h` a handler
of `pa` over that protocol lending each request `peerReqRes γn τ` and its goroutine's thread token
(`NewPeerHandler_dist.spec`'s post; #85 S2, 2026-12-05: the token `http.Serve_spec` passes since S1), with
`httpProcSlots` copies of `peerReqRes γn τ`. (#84 S4 track B, 2026-12-04: the members' proofs take it; `PeerServe_dist.spec`, the
axiom over the opaque `httpPeerSvc` and `peerHandlerOf`, is deleted.) -/
abbrev PeerServe_dist.specG : Prop :=
  ∀ (pl h : GoInterface) (pa : GoString) (γn : NetNames GF) (τ : SrvTr GF),
  {{ http.httpProtoAtG (Gg := hG.goose_globalGS) pa (raftProto (netRh γn)) ∗ netListenerOpen pl pa ∗
      http.handlerOk (raftHttpNet (netRh γn)) pa iprop(peerReqRes γn τ ∗ threadTok) h ∗
      ([∗list] _x ∈ List.replicate http.httpProcSlots (), peerReqRes γn τ) }}
    (App (App (Val (@! _root_.Perennial.net.http.Serve)) (Val #pl)) (Val #h))
  {{ (err : GoInterface), RET #err; True }}

end spec

end etcd_dist
end EtcdGrove
end Perennial

end
