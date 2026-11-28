/-
`rserver.ServerR`'s spec (hraft_robust: the restartable server machine's entry point, `rserver/rserver.go`), for
one generation.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.BootDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.DeployDefs
public import Dsverify.Proof.github_com.hashicorp.raft.Threads.QTok

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk]
  [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]

open github_com.hashicorp.raft.examples.hraftnet github_com.hashicorp.raft.examples.hraftnet.rserver

/-- `ServerR(d, i, DataDir)`, `i < K.D.ns`, `d` holding the deployment `K.D`: a generation of the restartable
machine of server `i + 1` (as `serverR.spec` at `i + 1`): `WellFormed(d)` holds and `i` is a server's index, so it
runs `serverR(d, i + 1, DataDir)`. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec : Prop :=
  ThreadBoundLe GF (2 ^ 28) →
  ∀ (K : HK GF) (dv : github_com.hashicorp.raft.examples.hraftnet.Deployment) (i : Nat) (rg : RG),
    i < K.D.ns →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver ∗
        hraft_dist.deployRepr dv K.D ∗ srvShareP K (i + 1) ∗ srvBoot ∗
        ⌜receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31⌝ ∗ threadTok ∗ rgInv K (i + 1) rg ∗ rgMain rg }}
      (App (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR)) (Val #dv))
        (Val #(W64 (i : Int)))) (Val #rDir))
    {{ RET #(); True }}

end spec

end Perennial
