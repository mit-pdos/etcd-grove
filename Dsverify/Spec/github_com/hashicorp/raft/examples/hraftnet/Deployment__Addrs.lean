/- Lean-first (no Rocq counterpart).

`hraftnet.Deployment.Addrs()`'s spec (the hraft kit's deployment, notes/dsv-hraft.md, "The
deployment"): every address of the deployment, in a new slice.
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

/-- Of a Go value `v` holding `D`, `v.Addrs()` returns a new slice of `D`'s addresses (`D.addrs`:
the servers' net/rpc addresses, their configuration addresses, the clients'). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.Deployment.Addrs.spec : Prop :=
  ∀ (v : github_com.hashicorp.raft.examples.hraftnet.Deployment) (D : hraft_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗ deployRepr v D }}
    (App (Val #(methods github_com.hashicorp.raft.examples.hraftnet.Deployment.ty go!"Addrs" #v)) (Val #()))
  {{ (sl : GoSlice), RET #sl; sl ↦* D.addrs }}

end spec

end Perennial
