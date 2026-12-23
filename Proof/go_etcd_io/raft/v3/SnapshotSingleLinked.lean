/- An installed snapshot came from a different elected node. This excludes
   live installs in a cluster allocated with only the local node, including
   when that node takes snapshots locally or restarts from disk. -/
module

public import Proof.go_etcd_io.raft.v3.InvNode
import all Proof.go_etcd_io.raft.v3.InvNode
import Proof.go_etcd_io.raft.v3.InvApi

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-- Ids with allocated election records. The allocation fixes the domain
    even when a node restarts with a different term. -/
@[no_expose] def Cluster.leaderIds (γ : Cluster) : GSet w64 := domSet γ.raft.reWins

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem snapshotLeader_mem (γ : Cluster) (sender term : w64) :
    snapshotLeader (GF := GF) γ sender term ⊢ ⌜sender ∈ γ.leaderIds⌝ := by
  unfold snapshotLeader isLeader isWin isWinCore
  iintro ⟨%q, %c, ⟨%γw, %F, %k, %M, %h, -, -, -, -⟩, -⟩
  ipureintro
  exact (GMap.elem_of_dom _ _).2 ⟨γw, h.1⟩

/-- Preserve the original Ready for callers which handle multiple nodes. -/
theorem readySnap_other_leader (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (l : SnapLoan) :
    readySnap (GF := GF) γ N id rd st ce es (some l) ⊢
      ⌜∃ sender ∈ γ.leaderIds, sender ≠ id⌝ ∗ readySnap γ N id rd st ce es (some l) := by
  refine (persistent_entails_left ?_).trans sep_comm.1
  unfold readySnap
  iintro ⟨-, -, -, -, -, -, -, ⟨-, #Hsrc, -⟩, -⟩
  icases nodeRestoreSource_leader γ id (snapId l.snap) $$ Hsrc with ⟨%sender, %term, %hne, #Hsl⟩
  ihave %hm := snapshotLeader_mem γ sender term $$ Hsl
  ipureintro
  exact ⟨sender, hm, hne⟩

theorem readySnap_singleton_false (γ : Cluster) (N : Namespace) (id : w64) (rd : Ready)
    (st : NodeDriverState) (ce : List LogEntry) (es : List EntryM) (l : SnapLoan)
    (hids : γ.leaderIds = GMap.listToSet [id]) :
    readySnap (GF := GF) γ N id rd st ce es (some l) ⊢ False := by
  iintro H
  icases readySnap_other_leader γ N id rd st ce es l $$ H with ⟨%h, -⟩
  obtain ⟨sender, hm, hne⟩ := h
  rw [hids, GMap.elem_of_list_to_set, List.mem_singleton] at hm
  exact absurd hm hne

end Perennial.EtcdGrove
end
