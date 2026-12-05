/-
**DRAFT interim trust boundary (#85 S6, h33, 2026-12-05; not linked; to drop once `peermembers/2026-12-04` lands)**:
`(*peerMembersHandler).ServeHTTP(w, r)` (`server/etcdserver/api/etcdhttp/peer.go:108-123`) of a members handler whose
`cluster` is a `*membership.RaftCluster` `cl` (its lock invariant at some side condition, `isRaftClusterG`, and its
id, `clusterCid`: what `Members()` and `ID()` take; branch `peermembers`' `rcClusterOk`) and whose `lg` is a zap
logger, on a request to `pa` the mux routes to `/members`, at the raft network's protocol (`raftHttpNet (netRh γn)`),
lending any `Rs` (the handler borrows nothing per request): it answers and returns, the writer committed. The
route-level form of `peerMembersHandler.ServeHTTP.spec rcClusterOk` at `raftProto` (whose `/members` clause its `200`
meets: `peerMembersProtoOk`'s narrowed form, branch `peermembers`). Consumed through `etcdhttp.membersRouteOk`
(`etcdhttp.membersRouteOk_of_specRaft`, `RouteAxCheck.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. -/
abbrev etcdhttp.peerMembersHandler.ServeHTTP.specRaft : Prop :=
  ∀ (γn : NetNames GF) (pa : GoString) (Rs : IProp GF) (cl : Loc) (RM : membership.RcSide GF) (cid : w64)
    (hl : Loc) (hv : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler)
    (pats : List GoString) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName) (rd : GoInterface),
  hv.cluster' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #cl →
  R.host = pa → http.muxRoute pats R = some membersPath →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp -∗
    membership.isRaftClusterG cl RM -∗ membership.clusterCid cl cid -∗
    hl ↦□ hv -∗ zapLoggerOk hv.lg' -∗
    http.reqAt r R rd -∗ □ ((raftHttpNet (netRh γn)).proto pa).req R γk -∗ http.reqTicketOnce R γk -∗
    http.reqBody (raftHttpNet (netRh γn)) pa R γk rd -∗
    http.respWriter (raftHttpNet (netRh γn)) (GoInterface.ok wi) pa R γk none [] -∗
    http.respHdrs (GoInterface.ok wi) [] -∗
    ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
    WP (App (App (Val (hl @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler.ty @!! go!"ServeHTTP"))
        (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, Rs ∗ http.handlerDone (raftHttpNet (netRh γn)) (GoInterface.ok wi) pa R γk v }}

end spec

end EtcdGrove
end Perennial
