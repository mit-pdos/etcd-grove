/- Lean-first (no Rocq counterpart).

`vsrnet.WellFormed`'s spec (the deployment check): it returns whether the deployment the Go value
holds is well formed (`vr_dist.Deployment.WF`).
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

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev github_com.tangledbytes.go_vsr.examples.vsrnet.WellFormed.spec : Prop :=
  ∀ (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (D : vr_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet ∗ deployRepr v D }}
    (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
