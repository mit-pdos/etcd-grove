/- Lean-first (no Rocq counterpart).

`gryffnet.WellFormed`'s spec (the deployment check): it returns whether the deployment the Go value
holds is well formed (`gryff_dist.Deployment.WF`).
-/
module

public import Gryff.Proof.gryff.examples.gryffnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : gryff.examples.gryffnet.Assumptions]

open gryff.examples.gryffnet gryff_dist

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev gryff.examples.gryffnet.WellFormed.spec : Prop :=
  ∀ (v : gryff.examples.gryffnet.Deployment) (D : gryff_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.gryff.examples.gryffnet ∗ deployRepr v D }}
    (App (Val (@! gryff.examples.gryffnet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
