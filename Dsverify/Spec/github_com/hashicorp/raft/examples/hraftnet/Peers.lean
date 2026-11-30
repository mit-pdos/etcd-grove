/- Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `hraftnet.Peers`'s spec (`export.go`: the exported
wrapper of `peers`, for the traced deployment `examples/antithesis`): `peers`'s. -/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- `Peers(d)`: a new map of every server's raft address to its net/rpc address in the deployment
`D` the Go value `v` holds (`peersUpTo D.srvA D.ns`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.Peers.spec : Prop :=
  ∀ (v : github_com.hashicorp.raft.examples.hraftnet.Deployment) (D : hraft_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
      hraft_dist.deployRepr v D }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.Peers)) (Val #v))
  {{ (m : Loc), RET #m; m ↦$ peersUpTo D.srvA D.ns }}

end spec

end Perennial
