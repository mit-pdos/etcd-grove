/-
`leasehttp.NewHandler(waitch, renew, timeToLive)` (`server/lease/leasehttp/http.go:51`). Lean-first; #85
(2026-12-04). (lease timing S5, 2026-12-06, ledger) Over the handler's three functions: the fix moved the
lessor calls into the server, whose `leaseRenewAsPrimary` and `leaseTimeToLiveAsPrimary` etcd passes.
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

/-- `NewHandler(waitch, renew, timeToLive)` of a `waitch` keeping `waitchOk`, a `renew` keeping
`renewFnOk` and a `timeToLive` keeping `ttlFnOk`: a `*leaseHandler` `h`, as an `http.Handler`, keeping
`leaseHandlerOk`, all three over the per-request resource `X` the handler lends its functions
(2026-12-07, ledger: a parameter, was `levelTok 0`). -/
abbrev leasehttp.NewHandler.spec : Prop :=
  ∀ (X : IProp GF) (rp : w64 → Rat → w64 → IProp GF) (nf gw : w64 → IProp GF) (wc rf tf : GoFunc),
  {{ leasehttp.waitchOk (GF := GF) wc ∗ leasehttp.renewFnOk X rp nf gw rf ∗ leasehttp.ttlFnOk X tf }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.leasehttp.NewHandler))
      (Val #wc)) (Val #rf)) (Val #tf))
  {{ (h : Loc), RET #(interface.mkOk (go.GoType.PointerType leaseHandler.ty) #h : GoInterface);
      leasehttp.leaseHandlerOk X rp nf gw h }}

end spec

end EtcdGrove
end Perennial
