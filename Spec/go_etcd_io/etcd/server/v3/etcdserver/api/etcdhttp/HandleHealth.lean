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
`503`. The others never answer `503` at `fl = false` (`healthSrv`: no alarm, voters only; auth off; a server that is
never stopped); at `fl = true`, those that make a serializable read may (`healthAddrOk`, `healthSerPaths`), since it may
be refused, or find the server stopped. Which it is, the member chooses here, when it installs them (`healthReadSrv`).
Nothing is promised of a member that does not answer. -/
abbrev etcdhttp.HandleHealth.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (lg mux s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) (c : w64)
    (γg : GoNames) (nv : Bool)
    (Fr : GName → IProp GF) (regs : List (GoString × GoInterface)),
  (∀ p ∈ go!"/health" :: etcdhttp.livezPaths ++ etcdhttp.readyzPaths, p ∉ regs.map Prod.fst) →
  etcdhttp.healthAddrOk (H.proto a) fl Fr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ etcdhttp.healthSrv s E ρ γr fl ∗
      etcdhttp.healthFreshAt E γr c Fr ∗ http.muxOwn mux regs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleHealth)) (Val #lg)) (Val #mux)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ RET #(); ∃ hs : List (GoString × GoInterface), http.muxOwn mux (regs ++ hs) ∗
      ⌜∀ p, p ∈ hs.map Prod.fst ↔ p ∈ go!"/health" :: etcdhttp.livezPaths ++ etcdhttp.readyzPaths⌝ ∗
      etcdhttp.healthRegsOk H a (etcdhttp.healthCall s E γr c fl γg nv) hs }}

end spec

end EtcdGrove
end Perennial
