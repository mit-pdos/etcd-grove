/-
Alternative contract for the peer promotion route, retained for
`promoteRouteOk_of_specRaft`. No axiom supplies it. Covered deployments exclude
`/members/promote/` on senders and use `promoteRouteOk_raft` in `PeerAssembly.lean`.
A deployment sending promotion requests would need a new ruling and a handler proof.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. -/
abbrev etcdhttp.peerMemberPromoteHandler.ServeHTTP.specRaft : Prop :=
  ∀ (γn : NetNames GF) (id : w64) (τ : SrvTr GF) (on : Bool) (E : apply.AEnv GF) (ρ : ReqNames)
    (pa : GoString) (sp cl hl : Loc)
    (hv : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler)
    (pats : List GoString) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName) (rd : GoInterface),
  go!"http://" ++ pa ∈ γn.dir id →
  hv.server' = interface.mkOk (go.GoType.PointerType EtcdServer.ty) #sp →
  hv.cluster' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl →
  R.host = pa → http.muxRoute pats R = some etcdhttp.promotePat →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp -∗
    srvNetMember γn sp id τ -∗ isServerReqM on sp E ρ -∗ srvClusterAddr sp ↦□ cl -∗
    hl ↦□ hv -∗ zapLoggerOk hv.lg' -∗
    http.reqAt r R rd -∗ □ ((raftHttpNet (netRh γn)).proto pa).req R γk -∗ http.reqTicketOnce R γk -∗
    http.reqBody (raftHttpNet (netRh γn)) pa R γk rd -∗
    http.respWriter (raftHttpNet (netRh γn)) (GoInterface.ok wi) pa R γk none [] -∗
    http.respHdrs (GoInterface.ok wi) [] -∗
    ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ peerReqRes γn τ -∗
    WP (App (App (Val (hl @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler.ty @!! go!"ServeHTTP"))
        (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, peerReqRes γn τ ∗ http.handlerDone (raftHttpNet (netRh γn)) (GoInterface.ok wi) pa R γk v }}

end spec

end EtcdGrove
end Perennial
