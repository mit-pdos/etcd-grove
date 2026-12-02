/- Lean-first (no Rocq counterpart).

`swiftnet.WellFormed`'s spec (the deployment check): it returns whether the deployment the Go value
holds is well formed (`quepaxa_dist.Deployment.WF`).
-/
module

public import QuePaxa.Proof.raxos.examples.quepaxanet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.examples.quepaxanet.Assumptions]

open raxos.examples.quepaxanet quepaxa_dist

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev raxos.examples.quepaxanet.WellFormed.spec : Prop :=
  ∀ (v : raxos.examples.quepaxanet.Deployment) (D : quepaxa_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.examples.quepaxanet ∗ deployRepr v D }}
    (App (Val (@! raxos.examples.quepaxanet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
