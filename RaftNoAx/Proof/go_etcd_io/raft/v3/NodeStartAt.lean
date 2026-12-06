-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/NodeStartAt.lean` (etc/copy-part.py; rerun it, do not edit).
/-
**A node's start state, sealed** (the one-`NewServer`-spec plan's M1, `notes/etcd-one-spec-plan.md` §2.1 and
"M1 decisions 2", 2026-12-06). Lean-first. Part of raft's node API (`etc/api/raft.txt`).

`raft.nodeStartAt cl N vs id st` (sealed): what a client holds to start node `id` of the cluster `cl` (invariant
namespace `N`, voters `vs`) in the start state `st`: a first start at the bootstrap contexts `ctxs` (`.boot ctxs`:
`nodeBoot`, the durable state at `RaftState.init` and the id's slot vacant), or a restart at the durable state `S`
(`.restart S`: `raftState` at `S` and the slot vacant). It names nothing of a client: the server passes its
namespace `srvClusterN` and its voters. Intro and elimination laws (`nodeStartAt_boot_iff`,
`nodeStartAt_restart_iff`). A module of its own, so that it rebuilds none of `InvNode`'s importers.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section start
variable [GooseExts]

/-- **A node's start state**: a first start at raft's bootstrap contexts (`StartNode`), or a restart at the durable
state its storage holds (`RestartNode`). -/
inductive raft.NodeStart where
  | boot (ctxs : List (List w8))
  | restart (S : RaftState)

end start

section api
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **What starts node `id` in state `st`** (sealed; exclusive): a first start's founder fact, the durable state at
`RaftState.init` and the slot vacant; a restart's durable state `S` and the slot vacant. -/
@[no_expose] def raft.nodeStartAt (cl : Cluster) (N : Namespace) (vs : List w64) (id : w64) :
    raft.NodeStart → IProp GF
  | .boot ctxs => iprop(nodeBoot cl N vs ctxs id ∗ raftState cl id RaftState.init ∗ nodeVacant cl id)
  | .restart S => iprop(raftState cl id S ∗ nodeVacant cl id)

/-- **A first start's state, introduced and eliminated.** -/
theorem raft.nodeStartAt_boot_iff (cl : Cluster) (N : Namespace) (vs : List w64) (id : w64)
    (ctxs : List (List w8)) :
    raft.nodeStartAt (GF := GF) cl N vs id (.boot ctxs) ⊣⊢
      nodeBoot cl N vs ctxs id ∗ raftState cl id RaftState.init ∗ nodeVacant cl id := by
  unfold raft.nodeStartAt; exact .rfl

/-- **A restart's state, introduced and eliminated.** -/
theorem raft.nodeStartAt_restart_iff (cl : Cluster) (N : Namespace) (vs : List w64) (id : w64) (S : RaftState) :
    raft.nodeStartAt (GF := GF) cl N vs id (.restart S) ⊣⊢ raftState cl id S ∗ nodeVacant cl id := by
  unfold raft.nodeStartAt; exact .rfl

end api

end EtcdGrove
end Perennial

end
