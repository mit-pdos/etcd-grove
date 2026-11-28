/-
`rserver.peers`'s spec (hraft_robust; the copy in `rserver/helpers.go` of hraftnet's `peers`): hraftnet's
`peers.spec`, at rserver's package.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- `peers(d)`: a new map of every server's raft address to its net/rpc address in the deployment
`D` the Go value `v` holds (`peersUpTo D.srvA D.ns`). -/
abbrev github_com.hashicorp.raft.examples.hraftnet.rserver.peers.spec : Prop :=
  ∀ (v : github_com.hashicorp.raft.examples.hraftnet.Deployment) (D : hraft_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver ∗
      hraft_dist.deployRepr v D }}
    (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.rserver.peers)) (Val #v))
  {{ (m : Loc), RET #m; m ↦$ peersUpTo D.srvA D.ns }}

end spec

end Perennial
