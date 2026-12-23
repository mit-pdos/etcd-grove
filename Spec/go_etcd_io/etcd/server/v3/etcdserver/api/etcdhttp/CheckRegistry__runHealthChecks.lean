/-
`reg.runHealthChecks(ctx, checkNames...)` (`server/etcdserver/api/etcdhttp/health.go`): the named checks, run.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthDefs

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

/-- Of registered names, on a request's context (of any ticket `γk`), borrowing the checks' `Rs`: every named check is run, and the
returned `Status` is `"success"` with every one's success, or `"error"` with some one's failure (`healthAll`); the
`Reason` is not specified. An unregistered name would panic. The checks may read the store, which relies on the
backend never being closed while requests are served: the resource that says so is in `Rs` (`healthCheckOk`). -/
abbrev etcdhttp.CheckRegistry.runHealthChecks.spec : Prop :=
  ∀ (Rs : IProp GF) (V : GName → GoString → Bool → IProp GF) (γk : GName) (reg : Loc) (ct : GoString) (m : GMap GoString GoFunc)
    (ctx : GoInterfaceOk) (sl : GoSlice) (ks : List GoString) (dq : DFrac),
  (∀ k ∈ ks, (m !! k).isSome) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ etcdhttp.healthRegOk Rs V reg ct m ∗
      http.srvReqCtxOk ctx ∗ sl ↦*{dq} ks ∗ Rs }}
    (App (App (Val (reg @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.CheckRegistry.ty @!! go!"runHealthChecks")) (Val #(GoInterface.ok ctx))) (Val #sl))
  {{ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthStatus), RET #h; sl ↦*{dq} ks ∗ Rs ∗
      etcdhttp.healthVerdict (etcdhttp.healthAll (V γk) (· ∈ ks)) h.Status' }}

end spec

end EtcdGrove
end Perennial
