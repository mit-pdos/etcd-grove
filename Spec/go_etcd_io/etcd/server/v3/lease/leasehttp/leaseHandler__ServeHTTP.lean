/-
`(*leaseHandler).ServeHTTP(w, r)` (`server/lease/leasehttp/http.go:58`): etcd's peer lease handler
(renewal at `LeasePrefix`, time-to-live at `LeaseInternalPrefix`). Lean-first; #85 (2026-12-04), in the
per-handler form of the #85 plan (issuecomment-7397436128): parametric in the network `H` and the
address `a`, with the pure premise that `a`'s protocol admits the handler's answers
(`leaseProtoOk`), the request knowledge of `a`'s protocol, and the per-request resource `levelTok 0` (the lessor's and the lease's level-0
token, `lessorLvl = leaseLvl = 0`) taken and given back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease.leasehttp

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`h.ServeHTTP(w, r)`** of a request to `a` on a lease path, as the peer mux hands it, with the
level-0 token: it returns, or panics (`Serve` recovers), with the token back and the writer
(`handlerDone`); every answer is an error status of `leaseErrStatuses` or a `200` (a time-to-live's at a
`leaseTTLBodyOk` body), which `a`'s protocol admits (`leaseProtoOk`). (P1 leasehttp, 2026-12-09, ledger) With the
request knowledge of `a`'s protocol (`□ (H.proto a).req R γk`, what `http.handlerFor` hands every handler), for the
time-to-live path's request clause (option 1 of #89 7439197748, not yet in `leaseProtoOk`). -/
abbrev leasehttp.leaseHandler.ServeHTTP.spec : Prop :=
  ∀ (H : http.HttpNet GF) (a : GoString) (γl : GName) (h : Loc) (wi : GoInterfaceOk) (r : Loc)
    (R : http.HReq) (γk : GName) (rd : GoInterface),
  R.host = a → leasehttp.leasePath R → leasehttp.leaseProtoOk (H.proto a) →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp -∗
    leasehttp.leaseHandlerOk h γl -∗
    http.reqAt r R rd -∗ □ (H.proto a).req R γk -∗ http.bodyReader rd R [] -∗
    http.respWriter H (GoInterface.ok wi) a R γk none [] -∗ http.respHdrs (GoInterface.ok wi) [] -∗
    ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ levelTok 0 -∗
    WP (App (App (Val (h @!! go.GoType.PointerType leaseHandler.ty @!! go!"ServeHTTP"))
      (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, levelTok 0 ∗ http.handlerDone H (GoInterface.ok wi) a R γk v }}

end spec

end EtcdGrove
end Perennial
