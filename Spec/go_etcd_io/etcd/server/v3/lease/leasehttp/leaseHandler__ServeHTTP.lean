/-
`(*leaseHandler).ServeHTTP(w, r)` (`server/lease/leasehttp/http.go:58`): etcd's peer lease handler
(renewal at `LeasePrefix`, time-to-live at `LeaseInternalPrefix`). Lean-first; #85 (2026-12-04), in the
per-handler form of the #85 plan (issuecomment-7397436128): parametric in the network `H` and the
address `a`, with the pure premise that `a`'s protocol admits the handler's answers
(`leaseProtoOk`), and the per-request resource `levelTok 0` (the lessor's and the lease's level-0
token, `lessorLvl = leaseLvl = 0`) taken and given back. (lease timing S5, 2026-12-06, ledger) The handler
keeps two functions instead of the lessor (`leaseHandlerOk h`, was `leaseHandlerOk h γl`), which it lends the
token to. (2026-12-07, ledger) The per-request resource is a parameter `X`, lent under a later (`▷ X`, what
etcd's peer mux can lend: its reader slot comes from a pool whose items are not timeless) and given back
(`X`): the handler lends it to its functions (`renewFnOk X`, `ttlFnOk X`); etcd's is the level-0 token and a
reader slot of the server's read loop's lock.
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
request's resource `X` under a later (the handler's functions' `X`, 2026-12-07: was the level-0 token): it
returns, or panics (`Serve` recovers), with `X` back and the writer
(`handlerDone`); every answer is an error status of `leaseErrStatuses` or a `200` (a time-to-live's at a
`leaseTTLBodyOk` body), which `a`'s protocol admits (`leaseProtoOk`). (P1 leasehttp, 2026-12-09, ledger) With the
request knowledge of `a`'s protocol (`□ (H.proto a).req R γk`, what `http.handlerFor` hands every handler), for the
time-to-live path's request clause (option 1 of #89 7439197748, not yet in `leaseProtoOk`). (#90 R2 texts 3+4,
2026-12-12) Over a promise `rp`: the handler's `renew` gives it (`renewFnOk`), and a keep-alive `200` carries it at the
request's send time (`leaseProtoOk`'s keep-alive clause). (#90 R2, lease handler, 2026-12-14) Over `leaseProtoOkNF`:
a keep-alive `404` is an answer only with the not-found evidence `nf` the handler's `renew` gives (`renewFnOk`), at the
grant witness `gw` the request carries. -/
abbrev leasehttp.leaseHandler.ServeHTTP.spec : Prop :=
  ∀ (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF) (H : http.HttpNet GF) (a : GoString)
    (h : Loc) (wi : GoInterfaceOk) (r : Loc) (R : http.HReq) (γk : GName) (rd : GoInterface),
  R.host = a → leasehttp.leasePath R → leasehttp.leaseProtoOkNF (H.proto a) rp nf gw →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp -∗
    leasehttp.leaseHandlerOk X rp nf gw h -∗
    http.reqAt r R rd -∗ □ (H.proto a).req R γk -∗ http.bodyReader rd R [] -∗
    http.respWriter H (GoInterface.ok wi) a R γk none [] -∗ http.respHdrs (GoInterface.ok wi) [] -∗
    ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ ▷ X -∗
    WP (App (App (Val (h @!! go.GoType.PointerType leaseHandler.ty @!! go!"ServeHTTP"))
      (Val #(GoInterface.ok wi))) (Val #r))
      {{ v, X ∗ http.handlerDone H (GoInterface.ok wi) a R γk v }}

end spec

end EtcdGrove
end Perennial
