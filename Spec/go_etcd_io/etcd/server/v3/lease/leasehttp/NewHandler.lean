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
`leaseHandlerOk`. -/
abbrev leasehttp.NewHandler.spec : Prop :=
  ∀ (wc rf tf : GoFunc),
  {{ leasehttp.waitchOk (GF := GF) wc ∗ leasehttp.renewFnOk rf ∗ leasehttp.ttlFnOk tf }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.leasehttp.NewHandler))
      (Val #wc)) (Val #rf)) (Val #tf))
  {{ (h : Loc), RET #(interface.mkOk (go.GoType.PointerType leaseHandler.ty) #h : GoInterface);
      leasehttp.leaseHandlerOk h }}

end spec

end EtcdGrove
end Perennial
