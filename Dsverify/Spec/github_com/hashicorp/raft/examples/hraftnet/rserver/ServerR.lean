/-
`rserver.ServerR`'s spec (hraft_robust: the restartable server machine, `rserver/rserver.go`), for one generation.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.BootDefs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.rserver.Base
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

/-- `ServerR(j, DataDir)`, `1 ≤ j ≤ 6`: a generation of the restartable server machine `j`, from its persistent
share, the generation's invariant `rgInv` (booted at the phase `pre`) and the main goroutine's resources
(`rgMain`): reads the marker; on a first start waits for the drawn size, takes the package, starts from empty stores,
bootstraps if a first voter, writes the marker; on a restart opens the stores; then runs raft over them (armed: its
crash state in `rgInv`), serves, and sleeps forever. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR.spec : Prop :=
  ThreadBoundLe GF (2 ^ 28) →
  ∀ (K : HK GF) (j : Nat) (rg : RG), 1 ≤ j → j ≤ 6 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.rserver ∗
        srvShareP K j ∗ srvBoot ∗ ⌜receiptBound GF ≤ 2 ^ 64 ∧ threadBound GF ≤ 2 ^ 31⌝ ∗ threadTok ∗
        rgInv K j rg ∗ rgMain rg }}
      (App (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR)) (Val #(W64 (j : Int))))
        (Val #rDir))
    {{ RET #(); True }}

end spec

end Perennial
