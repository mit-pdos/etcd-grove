/-
**DRAFT (#85, not linked)**: `(*peerMembersHandler).ServeHTTP(w, r)` (`peer.go`), with `etcdhttp` initialized (2026-12-04), in the per-handler
form of #85 (comment 7397436128): parametric in `H`, `a` and the borrowed `Rs`, with a protocol
premise; `clusterOk` is the cluster contract the caller fixes (membership's, at the link).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base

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

abbrev etcdhttp.peerMembersHandler.ServeHTTP.spec (clusterOk : GoInterface → IProp GF) : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (hl : Loc)
    (hv : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler)
    (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName) (rd : GoInterface),
  etcdhttp.peerMembersProtoOk (H.proto a) → R.host = a →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp -∗
    hl ↦□ hv -∗ zapLoggerOk hv.lg' -∗ □ clusterOk hv.cluster' -∗
    http.reqAt r R rd -∗ http.reqTicketOnce R γk -∗ http.reqBody H a R γk rd -∗
    http.respWriter H (GoInterface.ok wi) a R γk none [] -∗ http.respHdrs (GoInterface.ok wi) [] -∗
    ⌜go.typeSetContains wi.ty net.http.Flusher.ty = true⌝ -∗ Rs -∗
    WP (App (App (Val (hl @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMembersHandler.ty @!! go!"ServeHTTP"))
        (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, Rs ∗ http.handlerDone H (GoInterface.ok wi) a R γk v }}

end spec

end EtcdGrove
end Perennial
