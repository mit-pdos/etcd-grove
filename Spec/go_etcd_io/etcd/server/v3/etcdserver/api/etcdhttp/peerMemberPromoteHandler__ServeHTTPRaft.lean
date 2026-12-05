/-
**Interim trust boundary (#85 S5, h33, 2026-12-05; coordinator-E's ruling (c), #85 7429507165; reviewed
`notes/axiom-review/peer-promote-s5.md`, approved #85 7431609045; not linked)**:
`(*peerMemberPromoteHandler).ServeHTTP(w, r)` (`server/etcdserver/api/etcdhttp/peer.go:125-174`) of the promote
handler a started member `sp` builds (`newPeerMemberPromoteHandler(lg, s)`, `peer.go:94-100`: its `server` the
`*EtcdServer` `sp`, its `cluster` `sp`'s cluster `cl`, its `lg` a zap logger), on a request to the member's peer
address `pa` (`"http://" ++ pa ∈ γn.dir id`) that the mux routes to `/members/promote/`, at the raft network's
protocol (`raftHttpNet (netRh γn)`), lending the request `peerReqRes γn τ`: it does not get stuck and, when it returns, gives the resource and
the writer back (`http.handlerDone`: committed with an answer the protocol admits, or uncommitted on a panic, which
the post admits and `http.Serve` recovers; no absence of a panic is claimed). The promote route's part of the whole-handler axiom
`etcd_dist.NewPeerHandler_dist.wp_proof`, at the same member facts (`srvNetMember`, `isServerReqM`) and the same
per-request resource, **with the same known gap** (the axiom's docstring,
`Proof/.../etcdhttp/peerMemberPromoteHandler__ServeHTTPRaft.lean`). Consumed by the composed `newPeerHandler.spec`
through `etcdhttp.promoteRouteOk` (`etcdhttp.promoteRouteOk_of_specRaft`, `RouteAxCheck.lean`). Lean-first.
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
