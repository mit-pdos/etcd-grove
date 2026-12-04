/-
**DRAFT (#85, not linked)**: `(*peerMemberPromoteHandler).ServeHTTP(w, r)` (`peer.go`), in the
per-handler form of #85: `srvOk`/`clusterOk` the server and cluster contracts the caller fixes
(`PromoteMember`'s needs are R2's, `notes/axiom-review/peerserve-promote-confid.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs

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

abbrev etcdhttp.peerMemberPromoteHandler.ServeHTTP.spec
    (srvOk clusterOk : GoInterface → IProp GF) : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (hl : Loc)
    (hv : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler)
    (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName) (rd : GoInterface),
  etcdhttp.peerPromoteProtoOk (H.proto a) → R.host = a →
  ⊢ hl ↦□ hv -∗ zapLoggerOk hv.lg' -∗ □ clusterOk hv.cluster' -∗ □ srvOk hv.server' -∗
    http.reqAt r R rd -∗ http.reqTicketOnce R γk -∗ http.reqBody H a R γk rd -∗
    http.respWriter H (GoInterface.ok wi) a R γk none [] -∗ http.respHdrs (GoInterface.ok wi) [] -∗
    ⌜go.typeSetContains wi.ty net.http.Flusher.ty = true⌝ -∗ Rs -∗
    WP (App (App (Val (hl @!! go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.peerMemberPromoteHandler.ty @!!
          go!"ServeHTTP"))
        (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, Rs ∗ http.handlerDone H (GoInterface.ok wi) a R γk v }}

end spec

end EtcdGrove
end Perennial
