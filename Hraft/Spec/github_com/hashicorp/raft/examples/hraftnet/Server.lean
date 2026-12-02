/-
`hraftnet.Server`'s spec (the hraft kit's server machine's entry point, `server.go`; notes/dsv-hraft.md,
S5d, "The deployment").
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerShare
public import Hraft.Proof.github_com.hashicorp.raft.Threads.QTok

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
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet

/-- `Server(d, i)`, `i < K.D.ns`, `d` holding the deployment `K.D`: server `i + 1`'s machine (its share of
the deployment, `srvShare K (i + 1)`, and a thread token): `WellFormed(d)` holds and `i` is a server's
index, so it runs `server(d, i + 1)`. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.Server.spec : Prop :=
  ThreadBoundLe GF (2 ^ 28) →
  ∀ (K : HCluster GF) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment) (i : Nat), i < K.D.ns →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet ∗
        hraft_dist.deployRepr dv K.D ∗ srvShare K (i + 1) ∗ srvBoot ∗
        ⌜receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31⌝ ∗ threadTok }}
      (App (App (Val (@! Server)) (Val #dv)) (Val #(W64 (i : Int))))
    {{ RET #(); True }}

end spec

end Perennial
