/- Lean-first (no Rocq counterpart).

`craqnet.Deployment.Addrs`'s spec: a new slice of the deployment's addresses (`D.addrs`).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.despreston.go_craq.examples.craqnet.Assumptions]

open github_com.despreston.go_craq.examples.craqnet craq_dist

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses. -/
abbrev github_com.despreston.go_craq.examples.craqnet.Deployment.Addrs.spec : Prop :=
  ∀ (v : github_com.despreston.go_craq.examples.craqnet.Deployment) (D : craq_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.examples.craqnet ∗ deployRepr v D }}
    (App (Val #(methods github_com.despreston.go_craq.examples.craqnet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs }}

end spec

end Perennial
