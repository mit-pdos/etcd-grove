/- Lean-first (no Rocq counterpart).

`vsrnet.Deployment.Addrs`'s spec: a new slice of the deployment's addresses (`D.addrs`).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]

open github_com.tangledbytes.go_vsr.examples.vsrnet vr_dist

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses. -/
abbrev github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment.Addrs.spec : Prop :=
  ∀ (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (D : vr_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet ∗ deployRepr v D }}
    (App (Val #(methods github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs }}

end spec

end Perennial
