/- Lean-first (no Rocq counterpart).

`paxosnet.WellFormed`'s spec (the deployment check): it returns whether the deployment the Go value
holds is well formed (`paxos_dist.Deployment.WF`).
-/
module

public import Paxos.Proof.github_com.xiang90.paxos.examples.paxosnet.DeployRepr

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.paxos.examples.paxosnet.Assumptions]

open github_com.xiang90.paxos.examples.paxosnet paxos_dist

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev github_com.xiang90.paxos.examples.paxosnet.WellFormed.spec : Prop :=
  ∀ (v : github_com.xiang90.paxos.examples.paxosnet.Deployment) (D : paxos_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.paxos.examples.paxosnet ∗ deployRepr v D }}
    (App (Val (@! github_com.xiang90.paxos.examples.paxosnet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
