/-
`HandleHealth(lg, mux, srv)` (`server/etcdserver/api/etcdhttp/health.go`): registers a member's health endpoints.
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

/-- **The health endpoints of a started member**, on a mux with none of their patterns yet: `/health`, `/livez` and
`/readyz` with their checks' endpoints, all registered. `/health`, `/readyz` and `/readyz/linearizable_read` answer
`200` only with `Fr` of the request, from a linearizable read completed during it (`healthFreshAt`), and may answer
`503`. The others never answer `503` with auth off (`healthSrv`: no alarm, voters only); with auth on, those that make a
serializable read may (`healthAddrOk`, `healthSerPaths`), since it may be refused. Nothing is promised of a member
that does not answer. The checks read the store: they rely on the backend never being closed while requests are served,
which `healthSrv` (the store's handle in `healthReadSrv`) and each request's `srvRdCall` (a reader token of the store)
carry. -/
abbrev etcdhttp.HandleHealth.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (lg mux s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64)
    (Fr : GName → IProp GF) (regs : List (GoString × GoInterface)),
  (∀ p ∈ go!"/health" :: etcdhttp.livezPaths ++ etcdhttp.readyzPaths, p ∉ regs.map Prod.fst) →
  etcdhttp.healthAddrOk (H.proto a) ρ.kv.au Fr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ etcdhttp.healthSrv s E ρ γr ∗
      etcdhttp.healthFreshAt E γr c Fr ∗ http.muxOwn mux regs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth)) (Val #lg)) (Val #mux)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ RET #(); ∃ hs : List (GoString × GoInterface), http.muxOwn mux (regs ++ hs) ∗
      ⌜∀ p, p ∈ hs.map Prod.fst ↔ p ∈ go!"/health" :: etcdhttp.livezPaths ++ etcdhttp.readyzPaths⌝ ∗
      etcdhttp.healthRegsOk H a (srvRdCall s E γr c) hs }}

end spec

end EtcdGrove
end Perennial
