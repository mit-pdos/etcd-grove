/-
`checkAPI(ctx, lg, srv, serializable)` (`server/etcdserver/api/etcdhttp/health.go`): `/health`'s check that a read
succeeds within the server's request timeout. Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthRead

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- One read of a started member's server, with auth on or off (`healthReadSrv`), as
`readCheck`'s. Healthy, with what the read learned (`healthReadOk`); or, never of a serializable check at `fl = false`,
unhealthy with the reason `"RANGE ERROR:"` and the error's text. The timeout does not fail a serializable check. -/
abbrev etcdhttp.checkAPI.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (lg s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) (serializable : Bool)
    (γg : GoNames) (nv : Bool) (c : w64) (Q : List EntryModel → IProp GF) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗
      etcdhttp.healthReadSrv s E ρ γr fl ∗ etcdhttp.healthCtx ctx ∗ etcdhttp.healthCall s E γr c fl γg nv ∗ kvDep γr.kv Q ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkAPI)) (Val #(GoInterface.ok ctx))) (Val #lg)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s))) (Val #serializable))
  {{ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health), RET #h; etcdhttp.healthCall s E γr c fl γg nv ∗
      ((⌜h = ⟨go!"true", go!""⟩⌝ ∗ etcdhttp.healthReadOk E γr c F Q serializable) ∨
        ⌜(serializable = false ∨ fl = true) ∧ ∃ m : GoString, h = ⟨go!"false", go!"RANGE ERROR:" ++ m⟩⌝) }}

end spec

end EtcdGrove
end Perennial
