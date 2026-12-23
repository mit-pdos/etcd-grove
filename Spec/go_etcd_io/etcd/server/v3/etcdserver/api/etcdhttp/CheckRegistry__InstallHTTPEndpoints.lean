/-
`reg.InstallHTTPEndpoints(lg, mux)` (`server/etcdserver/api/etcdhttp/health.go`): the registry's endpoint and one
endpoint for each of its checks.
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

/-- On a mux with none of the patterns yet: `/ct` and every `/ct/k` registered, in some order (Go's map order; the
post gives the set of patterns). `/ct` answers `200` only with every check's success and `503` only with some
one's failure; `/ct/k` likewise of the check `k` alone, its outcome facts `V γk k` of the request's ticket `γk`. Each request borrows the checks'
`Rs`. The checks may read the store, which relies on the backend never being closed while requests are served: the
resource that says so is in `Rs` (`healthCheckOk`). -/
abbrev etcdhttp.CheckRegistry.InstallHTTPEndpoints.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) (reg mux lg : Loc)
    (ct : GoString) (m : GMap GoString GoFunc) (regs : List (GoString × GoInterface)),
  etcdhttp.healthRoot ct ∉ regs.map Prod.fst →
  (∀ k, (m !! k).isSome → etcdhttp.healthSub ct k ∉ regs.map Prod.fst) →
  etcdhttp.healthProtoOk (H.proto a) (etcdhttp.healthRoot ct) (fun γk => etcdhttp.healthAll (V γk) (fun k => (m !! k).isSome)) →
  (∀ k, (m !! k).isSome → etcdhttp.healthProtoOk (H.proto a) (etcdhttp.healthSub ct k) (fun γk => V γk k)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗
      etcdhttp.healthRegOk Rs V reg ct m ∗ http.muxOwn mux regs }}
    (App (App (Val (reg @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry.ty @!! go!"InstallHTTPEndpoints")) (Val #lg)) (Val #mux))
  {{ RET #(); ∃ hs : List (GoString × GoInterface), http.muxOwn mux (regs ++ hs) ∗
      ⌜∀ p, p ∈ hs.map Prod.fst ↔ p = etcdhttp.healthRoot ct ∨ ∃ k, (m !! k).isSome ∧ p = etcdhttp.healthSub ct k⌝ ∗
      etcdhttp.healthRegsOk H a Rs hs }}

end spec

end EtcdGrove
end Perennial
