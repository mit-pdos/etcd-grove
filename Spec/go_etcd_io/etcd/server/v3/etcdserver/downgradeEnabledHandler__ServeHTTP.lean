/-
`(*downgradeEnabledHandler).ServeHTTP(w, r)` (`server.go:671-693`): the peer mux's
`/downgrade/enabled` handler. Lean-first (no Rocq counterpart); #85 (2026-12-04), for
`NewPeerHandler_dist`'s proof.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`h.ServeHTTP(w, r)`** of a request to `a` routed to `DowngradeEnabledPath`, on any network `H`
whose protocol at `a` admits the handler's answers (`dgProtoOk`), with the read loop's reader slot
(`srvReadReader`, `LinearizableReadNotify`'s; given back;
under a later in the precondition, #85 h39, 2026-12-05, ledger: what the peer mux can lend, stripped by the call's
first step): it answers and returns, the writer
committed (`handlerDone`). A method other than `GET` gets `405` (`Allow: GET`); else, with
`X-Etcd-Cluster-ID` set to the cluster's id, a linearizable read on a fresh
`WithTimeout(Background(), ReqTimeout())` context; its failure a `500`, else a `200` of the cluster's
downgrade flag (`text/plain`, `"true"` or `"false"`). -/
abbrev downgradeEnabledHandler.ServeHTTP.spec : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (s : Loc) (γr : ReadNames) (F : List EntryModel → KVState)
    (h : Loc) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName) (rd : GoInterface),
  dgProtoOk (H.proto a) → R.path = dgPath →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    dgHandlerOk s γr F h -∗ http.reqAt r R rd -∗
    http.respWriter H (GoInterface.ok wi) a R γk none [] -∗ http.respHdrs (GoInterface.ok wi) [] -∗
    ▷ srvReadReader s γr -∗
    WP (App (App (Val (h @!! go.GoType.PointerType downgradeEnabledHandler.ty @!! go!"ServeHTTP"))
      (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, srvReadReader s γr ∗ http.handlerDone H (GoInterface.ok wi) a R γk v }}

end spec

end EtcdGrove
end Perennial
