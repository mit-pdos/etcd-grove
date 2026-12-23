/-
`reg.installRootHTTPEndpoint(lg, mux, checks...)` (`server/etcdserver/api/etcdhttp/health.go`): the registry's own
endpoint, `/livez` or `/readyz`, which runs the given checks.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthDefs
public import GooseLang.Ext.Fs.Specs
public import Spec.go_uber_org.zap.Defs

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

/-- Of registered names `ks` (a read-only slice, which the handler keeps), on a mux with no such pattern yet: the
registry's path registered, its handler answering `200` only with every check's success and `503` only with some
one's failure (`healthProtoOk` of `healthAll`, in no order of the names), each request borrowing the checks' `Rs`.
The checks may read the store, which relies on the backend never being closed while requests are served: the
resource that says so is in `Rs` (`healthCheckOk`). -/
abbrev etcdhttp.CheckRegistry.installRootHTTPEndpoint.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) (reg mux lg : Loc)
    (ct : GoString) (m : GMap GoString GoFunc) (regs : List (GoString × GoInterface))
    (sl : GoSlice) (ks : List GoString),
  (∀ k ∈ ks, (m !! k).isSome) → etcdhttp.healthRoot ct ∉ regs.map Prod.fst →
  etcdhttp.healthProtoOk (H.proto a) (etcdhttp.healthRoot ct) (fun γk => etcdhttp.healthAll (V γk) (· ∈ ks)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗
      etcdhttp.healthRegOk Rs V reg ct m ∗ sl ↦*{DFrac.discard} ks ∗ http.muxOwn mux regs }}
    (App (App (App (Val (reg @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry.ty @!! go!"installRootHTTPEndpoint")) (Val #lg)) (Val #mux)) (Val #sl))
  {{ RET #(); ∃ h : GoInterface, http.muxOwn mux (regs ++ [(etcdhttp.healthRoot ct, h)]) ∗
      etcdhttp.healthRegsOk H a Rs [(etcdhttp.healthRoot ct, h)] }}

end spec

end EtcdGrove
end Perennial
