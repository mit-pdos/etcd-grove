/- Lean-first (no Rocq counterpart).

`hraftnet.WellFormed`'s spec (the hraft kit's deployment check, notes/dsv-hraft.md, "The deployment"):
it returns whether the deployment the Go value holds is well formed (`hraft_dist.Deployment.WF`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet hraft_dist

/-- `WellFormed(d)`: true exactly when the deployment `D` the Go value `v` holds is well formed. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.WellFormed.spec : Prop :=
  ∀ (v : github_com.hashicorp.raft.examples.hraftnet.Deployment) (D : hraft_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗ deployRepr v D }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.WellFormed)) (Val #v))
  {{ RET #(decide D.WF); True }}

end spec

end Perennial
