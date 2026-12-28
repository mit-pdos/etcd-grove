/-
`installLivezEndpoints(lg, mux, server)` (`server/etcdserver/api/etcdhttp/health.go`): `/livez`'s registry.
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

/-- On a mux with neither pattern yet: `/livez` and `/livez/serializable_read` registered. At `fl = false` (auth
off, and a server that is never stopped: `healthReadSrv`) neither ever answers `503`: a serializable read is answered from
the member's own index, whatever the request's context. At `fl = true` the read may be refused, or find the server stopped,
so both may (`healthSure`). Each request borrows one read call's resources
(`healthCall`). -/
abbrev etcdhttp.installLivezEndpoints.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (lg mux s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) (c : w64)
    (γg : GoNames) (nv : Bool)
    (regs : List (GoString × GoInterface)),
  (∀ p ∈ etcdhttp.livezPaths, p ∉ regs.map Prod.fst) →
  (∀ p ∈ etcdhttp.livezPaths, etcdhttp.healthProtoOk (H.proto a) p (etcdhttp.healthSure fl)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ etcdhttp.healthReadSrv s E ρ γr fl ∗
      http.muxOwn mux regs }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.installLivezEndpoints)) (Val #lg)) (Val #mux)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s)))
  {{ RET #(); ∃ hs : List (GoString × GoInterface), http.muxOwn mux (regs ++ hs) ∗
      ⌜∀ p, p ∈ hs.map Prod.fst ↔ p ∈ etcdhttp.livezPaths⌝ ∗
      etcdhttp.healthRegsOk H a (etcdhttp.healthCall s E γr c fl γg nv) hs }}

end spec

end EtcdGrove
end Perennial
