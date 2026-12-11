-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/ReadyBootCommitFacts.lean` (etc/copy-part.py; rerun it, do not edit).
/- bootcommit (T-b) (2026-12-10, coordinator-E #84, text approved 7592579325): a `Ready`'s hard
state covers the bootstrap log, proved: `readyEnterAt_bootCommit_holds : readyEnterAt_bootCommit.law`.
The fact comes from `run` (`RunNodeOk`: the `RawNode`'s commit lower bound past the bootstrap log,
`StartNode`'s bootstrap or `RestartNode`'s premise `γ.bootLen ≤ σ.rcommit`) through `readyCut` into
the sealed `readyEnterAtI`, whose after-state's hard state is the `Ready`'s. -/
module
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
public import RaftNoAx.Spec.go_etcd_io.raft.v3.ReadyBootCommit
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **A boot member's `Ready` hard state covers the bootstrap log** (`readyEnterAt_bootCommit.law`):
the batch's after-state's hard state has commit index at least `γ.bootLen` (`readyEnterAtI`'s fact,
from `readyCut`; in fact at every node of the node API, the boot voters' premise unused). -/
theorem readyEnterAt_bootCommit_holds : readyEnterAt_bootCommit.law (GF := GF) := by
  intro n γ N id st st' ms wp _
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readyEnterAt ApiImpl.readyEnterAtI
  iintro ⟨%γn, %ds', %es, %L, %W, %E0, %nb, %Hp, -⟩
  ipureintro
  right
  unfold Cluster.bootLen
  exact Hp.2.2.2.2.2.2.2.2.2.2
