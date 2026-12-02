/- Lean-first (no Rocq counterpart).

`craqnet.WellFormed`'s spec (the deployment check): it returns whether the deployment the Go value
holds is well formed (`craq_dist.Deployment.WF`).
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

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev github_com.despreston.go_craq.examples.craqnet.WellFormed.spec : Prop :=
  ∀ (v : github_com.despreston.go_craq.examples.craqnet.Deployment) (D : craq_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.despreston.go_craq.examples.craqnet ∗ deployRepr v D }}
    (App (Val (@! github_com.despreston.go_craq.examples.craqnet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
