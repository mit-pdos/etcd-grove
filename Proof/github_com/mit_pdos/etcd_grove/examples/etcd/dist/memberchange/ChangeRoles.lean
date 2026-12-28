/- Relate the configuration change actually supplied to Raft to the
   roles recovered from the server's post-apply member records. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.RestartRoles
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.SpareURLs
public import Proof.go_etcd_io.raft.v3.MembershipChanges

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter
open go_etcd_io.raft.v3

variable {V L : GSet w64}

theorem HasRoles.erase {mem : GMap w64 apply.MemberM} (hr : HasRoles mem V L) (k : w64) :
    HasRoles (mem.delete k) (GMap.delete k V) (GMap.delete k L) := by
  have eraseRole (S : GSet w64) (b : Bool)
      (hs : ∀ i, i ∈ S ↔ ∃ m, mem !! i = some m ∧ m.isLearner = b) (i : w64) :
      i ∈ (GMap.delete k S : GSet w64) ↔
        ∃ m, (mem.delete k) !! i = some m ∧ m.isLearner = b := by
    rw [GMap.elem_of_gset]
    by_cases he : k = i
    · subst i
      simp
    · rw [GMap.lookup_delete_ne _ he, GMap.lookup_delete_ne _ he, ← GMap.elem_of_gset, hs]
  exact ⟨eraseRole V false hr.1, eraseRole L true hr.2⟩

/-- The writer removes only the extra member. Even if it was promoted, the
    original voters are still present after the deletion. -/
theorem Tracks.voter_remains {d : Deployment} {mem : GMap w64 apply.MemberM}
    {x : View} (ht : Tracks mem (x :: d.members.map (initialMemberView d)))
    (hd : d.WellFormed) (hr : HasRoles mem V L) :
    (GMap.delete x.1 V : GSet w64) ≠ ∅ := by
  obtain ⟨t, he, hw⟩ := hd
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil d.members (by rw [← he.1]; exact hw.1)
  have h := ht.remove.values (initialMemberView d m) (List.mem_map_of_mem hm)
  obtain ⟨a, ha, hv⟩ := Option.map_eq_some_iff.mp h
  have hrole : a.isLearner = false := congrArg (fun v : View => v.2.2) hv
  have hm' := ((hr.erase x.1).1 _).mpr ⟨a, ha, hrole⟩
  intro hempty
  rw [hempty] at hm'
  exact GMap.not_elem_of_empty _ hm'

variable [GooseExts] {r : apply.RestM} {removed : List w64}

/-- An invalid change is still committed. The server skips its writes and gives
    Raft a change with ID zero. Both projections retain their previous roles. -/
theorem rejected_change (cc : ConfChangeM) (hf : membership.ccValidOn r.bk cc = false)
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    ccRest true cc r = r ∧
    Membership.applyChange (.v1 (membership.ccRaftEff r.bk cc)) ⟨V, ∅, L, ∅, false⟩ =
      some ⟨V, ∅, L, ∅, false⟩ := by
  refine ⟨by simp [ccRest, hf], Membership.applyChange_keepRoles _ (.inl ?_) hv⟩
  simp [membership.ccRaftEff, hf]

/-- Removal of a live learner or voter updates the persisted records, the
    tombstones and the Raft configuration together. The caller must show
    that the removed ID is nonzero and at least one voter remains. -/
theorem MemberImage.remove_step (hi : MemberImage r removed) (hr : HasRoles r.mem V L)
    (cc : ConfChangeM) (ht : cc.type = W32 1) (hn : cc.nodeId ≠ W64 0)
    {m : apply.MemberM} (hm : r.mem !! cc.nodeId = some m)
    (hremain : (GMap.delete cc.nodeId V : GSet w64) ≠ ∅)
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    MemberImage (ccRest true cc r) (cc.nodeId :: removed) ∧
    HasRoles (ccRest true cc r).mem (GMap.delete cc.nodeId V) (GMap.delete cc.nodeId L) ∧
    Membership.applyChange (.v1 (membership.ccRaftEff r.bk cc)) ⟨V, ∅, L, ∅, false⟩ =
      some ⟨GMap.delete cc.nodeId V, ∅, GMap.delete cc.nodeId L, ∅, false⟩ := by
  have hok := hi.remove_valid cc ht hm
  refine ⟨hi.ccRemove cc ht hok, ?_, ?_⟩
  · unfold ccRest
    rw [ite_eq_left ⟨rfl, hok⟩, ite_eq_right (show cc.type ≠ W32 0 by
      rw [ht]; exact (by decide : (W32 1 : w32) ≠ W32 0)), ite_eq_left ht]
    exact hr.erase cc.nodeId
  · rw [membership.ccRaftEff, ite_eq_left hok]
    exact Membership.applyChange_removeMember cc ht hn hremain hv

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
