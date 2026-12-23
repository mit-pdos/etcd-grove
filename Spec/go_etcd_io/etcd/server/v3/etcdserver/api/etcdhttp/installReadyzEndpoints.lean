/-
`installReadyzEndpoints(lg, mux, server)` (`server/etcdserver/api/etcdhttp/health.go`): `/readyz`'s registry.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealthDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- On a mux with none of the patterns yet: `/readyz` and its four checks' endpoints registered. `/readyz` and
`/readyz/linearizable_read` answer `200` only with `Fr` of the request, from a linearizable read completed during it;
`/readyz/data_corruption` and `/readyz/non_learner` never answer `503`, and `/readyz/serializable_read` only with auth on
(`healthSrv`, which relies on the backend being open while requests are served).
Each request borrows one read call's resources (`srvRdCall`). -/
abbrev etcdhttp.installReadyzEndpoints.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (lg mux s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64)
    (Fr : GName → IProp GF) (regs : List (GoString × GoInterface)),
  (∀ p ∈ etcdhttp.readyzPaths, p ∉ regs.map Prod.fst) → etcdhttp.healthAddrOk (H.proto a) ρ.kv.au Fr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ etcdhttp.healthSrv s E ρ γr ∗
      etcdhttp.healthFreshAt E γr c Fr ∗ http.muxOwn mux regs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.installReadyzEndpoints)) (Val #lg)) (Val #mux)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ RET #(); ∃ hs : List (GoString × GoInterface), http.muxOwn mux (regs ++ hs) ∗
      ⌜∀ p, p ∈ hs.map Prod.fst ↔ p ∈ etcdhttp.readyzPaths⌝ ∗
      etcdhttp.healthRegsOk H a (srvRdCall s E γr c) hs }}

end spec

end EtcdGrove
end Perennial
