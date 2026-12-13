/- Lean-first. G10/F4 (#92). The server's effective conf change at a leader. -/
module

public import Proof.go_etcd_io.raft.v3.Founder
public import Proof.go_etcd_io.raft.v3.InvApiView
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCfgView

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.Founder

open go_etcd_io.raft.v3 ApiImpl
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- I-R. At the node API's actual view, the server's v1 change can only skip
the change or make a voter of an already tracked id. In either case applyOne
leaves the configuration and learner flags identical. The separate guard on
the id excludes a transient call to initProgress even if the end maps agree. -/
theorem leader_apply {γ : RaftNames} {rs : RNState} {cf : CfgM} {s : NState}
    {V : GSet w64} {D : List EntryModel} {v : ConfigView}
    (ht : RNTie γ rs (stOf v.membership) cf s) (hd : rs.mode.isDyn = true)
    (hr : s.role = .leader) (hv : srvCfgOk V D v) {m : ConfChangeM}
    (hm : ccApplyOk V m) (bk : GMap GoString backend.BktData) :
    rs.bpend = false ∧ ∀ cc ∈ (ccV2Of (.v1 (membership.ccRaftEff bk m))).2,
      (cc.NodeId' = W64 0 ∨ cc.Type' = W32 0 ∧ cc.NodeId' ∈ rs.cfg.prs) ∧
      applyOne cc rs.cfg = some rs.cfg := by
  rw [hv.2.1, stOf_simple] at ht
  have hinv := cfgInv_cfgState V ∅ (fun k hk => absurd hk (GMap.not_elem_of_empty _))
  obtain ⟨hb, hpr⟩ := tracked_of_leader ht hd hr hinv (v := m.nodeId) hm.2.1
  refine ⟨hb, ?_⟩
  intro cc hcc
  simp only [ccV2Of, List.mem_singleton] at hcc
  subst cc
  unfold membership.ccRaftEff
  split
  · by_cases hz : m.nodeId = W64 0
    · exact ⟨.inl hz, no_change _ _ (.inl hz)⟩
    refine ⟨.inr ⟨hm.1, hpr⟩, ?_⟩
    rw [add_tracked _ _ hz hm.1 hpr, ← ht.gc_eq hb hd]
    simp only [cfgState, cfgM]
    rw [GMap.delete_empty, cfgFlags_insert_voter V ∅ m.nodeId (GMap.not_elem_of_empty _),
      GMap.insert_id _ _ _ ((GMap.elem_of_gset _ _).1 hm.2.1)]
  · exact ⟨.inl rfl, no_change _ _ (.inl rfl)⟩


section durable
open Iris Iris.BI Iris.ProofMode
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- I-W. The API's durable state has an entered half, including after
a generation change. Read the term bound without consuming that half. -/
theorem state_ack (γ : ApiImpl.Cluster) (id t i : w64) (S : RaftState) (ht : 0 < uint.Z t) :
    ⊢ raftStateU (GF := GF) γ id S -∗ ackFrag γ.raft id t i -∗
      raftStateU γ id S ∗ ⌜0 < uint.Z S.term⌝ := by
  unfold raftStateU ownDurGhost
  iintro ⟨⟨%E, Hsh, #Hd, #Hs⟩, Hlb, Hinv⟩ #Ha
  icases ack_excludes_blank γ.raft id _ S E t i ht $$ Hsh Hd Ha with ⟨Hsh, %Hpos⟩
  iframe Hlb Hinv
  isplitl
  · iexists E; iframe Hsh Hd Hs
  · ipureintro; exact Hpos

/-- I-N. F3 already excludes a blank destination when the snapshot's
last term is strictly below the message term. Equality remains open. -/
theorem older_snapshot (γ : ApiImpl.Cluster) (m : Msg) (S : RaftState) (ht : m.ty = .snap)
    (hold : uint.Z m.logterm < uint.Z m.term) :
    ⊢ raftStateU (GF := GF) γ m.dst S -∗ recvMsg γ.raft m -∗
      raftStateU γ m.dst S ∗ ⌜0 < uint.Z S.term⌝ := by
  unfold recvMsg msgF3
  rw [ht]
  iintro Hs ⟨-, #Hf⟩
  icases Hf with (%Hle | ⟨%i, #Ha⟩)
  · exact absurd Hle (Int.not_le.mpr hold)
  · iapply state_ack γ m.dst m.term i S (by word) $$ Hs Ha

end durable
end Perennial.EtcdGrove.Founder
