/- Lean-first (no Rocq counterpart).

`rabianet.WellFormed`'s spec (the deployment check): it returns whether the deployment the Go value
holds is well formed (`rabia_dist.Deployment.WF`).
-/
module

public import Rabia.Proof.rabia.examples.rabianet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rabia.examples.rabianet.Assumptions]

open rabia.examples.rabianet rabia_dist

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev rabia.examples.rabianet.WellFormed.spec : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗ deployRepr v D }}
    (App (Val (@! rabia.examples.rabianet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
