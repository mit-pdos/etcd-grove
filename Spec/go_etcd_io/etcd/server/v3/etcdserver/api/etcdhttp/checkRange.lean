/-
`checkRange(ctx, srv, serializable)` (`server/etcdserver/api/etcdhttp/health.go`): a health check's read of the store,
attached to the server. Lean-first; #102 item 6, 2026-12-27.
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

/-- One read of a started member's server (`healthReadSrv`) at the context `ctx`, with one check's resources (`healthCall`,
given back): it succeeds, with what it learned (`healthReadOk`), or fails with one of `healthReadErr`'s errors, never at
`fl = false` if it is serializable. -/
abbrev etcdhttp.checkRange.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (fl : Bool) (serializable : Bool)
    (γg : GoNames) (nv : Bool) (c : w64) (Q : List EntryModel → IProp GF) (F : mvcc.Log),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      etcdhttp.healthReadSrv s E ρ γr fl ∗ etcdhttp.healthCtx ctx ∗ etcdhttp.healthCall s E γr c fl γg nv ∗ kvDep γr.kv Q ∗
      srvApi.kvLogLb E.γs F }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkRange)) (Val #(GoInterface.ok ctx))) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s))) (Val #serializable))
  {{ (err : GoInterface), RET #err; etcdhttp.healthCall s E γr c fl γg nv ∗
      ((⌜err = GoInterface.nil⌝ ∗ etcdhttp.healthReadOk E γr c F Q serializable) ∨
        etcdhttp.healthReadErr fl serializable err) }}

end spec

end EtcdGrove
end Perennial
