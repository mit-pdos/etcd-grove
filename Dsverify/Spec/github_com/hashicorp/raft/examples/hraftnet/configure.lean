/-
`hraftnet.configure`'s spec (the hraft kit's configuration protocol, notes/dsv-hraft.md, S5g).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.ConfDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [π : NetProtoGS]

open github_com.hashicorp.raft.examples.hraftnet

/-- `configure(d, n0)`: the drawn size `n0` (`chosen γc n`, a size for the deployment `D`'s servers,
at most 255 of them) sent to every server machine's configuration address, each until it
acknowledges it. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.configure.spec : Prop :=
  ∀ (γc : GName) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment)
    (D : hraft_dist.Deployment) (n : Nat), N0Ok D.ns n → D.ns ≤ hraft_dist.maxServers →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
        hraft_dist.deployRepr dv D ∗ confProtos (G := hG.goose_globalGS) γc D ∗ chosen γc n }}
      (App (App (Val (@! configure)) (Val #dv)) (Val #(W64 (n : Int))))
    {{ RET #(); True }}

end spec

end Perennial
