-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RestartTracker.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

## The tracker of a restarted `RawNode` (2026-12-04, raft boot-pending, session bp8)

`NewRawNode.spec` takes the storage's `ConfState` restorable to the tracker `stOf m`, with fewer than
`2^62` ids and well formed (`ConfStateOk`). The restart (`RawNodeStart.lean`'s `restartAtSpec`,
`RestartNode.lean`) gets them from `m`: a valid restorable membership when it is the cluster's at the
configuration point (`confAt`), or, at a boot-pending view (`bootPend`), the bootstrap log's first `a`
voters (valid for `a > 0`, no voter `0`), or the empty membership at `a = 0` (`Restore`'s no-op).
Shared by both proofs, which may not import each other (import tiers).
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRestore
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiView
public import RaftNoAx.Proof.go_etcd_io.raft.v3.ConfchangeApiImpl
public import RaftNoAx.Proof.go_etcd_io.raft.v3.CCApplyC

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace ApiImpl

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- (session bp8) A list's set has at most its length. -/
theorem restart_size_listToSet_le (l : List w64) : GMap.size (GMap.listToSet l) ≤ l.length := by
  induction l with
  | nil => show GMap.size (∅ : GSet w64) ≤ 0; rw [GMap.size_empty]; exact Nat.le_refl 0
  | cons x l ih =>
    rw [GMap.listToSet_cons, GMap.size_union_alt, GMap.size_singleton, List.length_cons]
    have := GMap.subseteq_size (GMap.difference_subseteq (GMap.listToSet l) {[x]})
    omega

/-- (session bp8) **A boot-pending view's tracker**: the bootstrap log's first `a` voters, valid and
restorable for `a > 0` (no voter `0`, `bootPend`'s last conjunct), the empty membership at `a = 0`. -/
theorem bootPfx_trackable (γ : EtcdGrove.Cluster) (a : Nat) (m : Membership) (hbp : bootPend γ a m)
    (hsz : γ.bootLen < 2 ^ 62) :
    (memValid m ∧ W64 0 ∉ m.ids ∧ ∀ k, k ∈ m.learnersNext → k ∉ m.voters) ∨
      m = Membership.simple ∅ := by
  obtain ⟨hlt, rfl, -, hz⟩ := hbp
  unfold bootPfx
  cases a with
  | zero => right; rfl
  | succ a =>
    left
    have hl := γ.bootVoters_length
    have h0 : 0 < (γ.bootVoters.take (a + 1)).length := by rw [List.length_take]; omega
    have hne : GMap.listToSet (γ.bootVoters.take (a + 1)) ≠ ∅ := by
      intro h
      have hm := (GMap.elem_of_list_to_set _ _).2 (List.getElem_mem h0)
      rw [h] at hm
      exact GMap.not_elem_of_empty _ hm
    have hs := restart_size_listToSet_le (γ.bootVoters.take (a + 1))
    rw [List.length_take] at hs
    refine ⟨memValid_simple _ hne (by omega), fun h => ?_,
      fun k hk => absurd hk (GMap.not_elem_of_empty k)⟩
    simp only [Membership.ids, Membership.simple] at h
    rcases (GMap.elem_of_union _ _ _).1 h with h | h
    · rcases (GMap.elem_of_union _ _ _).1 h with h | h
      · rcases (GMap.elem_of_union _ _ _).1 h with h | h
        · exact hz (List.mem_of_mem_take ((GMap.elem_of_list_to_set _ _).1 h))
        · exact GMap.not_elem_of_empty _ h
      · exact GMap.not_elem_of_empty _ h
    · exact GMap.not_elem_of_empty _ h

/-- (session bp8) **`NewRawNode`'s tracker premises** from the conf state reporting `m`: a valid
restorable membership, or the empty one (`ConfStateOk`'s other disjunct, `Restore`'s no-op). -/
theorem restart_tracker (csm : ConfStateM) (m : Membership) (Hcs : confStateIs csm m)
    (H : (memValid m ∧ W64 0 ∉ m.ids ∧ ∀ k, k ∈ m.learnersNext → k ∉ m.voters) ∨
      m = Membership.simple ∅) :
    restoreM csm.VotersOutgoing' csm.Voters' csm.Learners' csm.LearnersNext' csm.AutoLeave' =
      some (stOf m) ∧
    (GMap.size (GMap.listToSet csm.Voters' ∪ GMap.listToSet csm.VotersOutgoing' ∪
      GMap.listToSet csm.Learners' ∪ GMap.listToSet csm.LearnersNext') : Int) ≤ 2 ^ 62 ∧
    ConfStateOk csm := by
  rcases H with ⟨Hvalm, Hres⟩ | rfl
  · obtain ⟨HcsWf, Hrestore⟩ := restore_of_confStateIs csm m Hcs Hvalm Hres
    refine ⟨Hrestore, ?_, ?_⟩
    · obtain ⟨hV, hVO, hL, hLN, -⟩ := Hcs
      rw [cc_listToSet_of_perm hV, cc_listToSet_of_perm hVO, cc_listToSet_of_perm hL,
        cc_listToSet_of_perm hLN]
      have h2 := memOf_ids_of_inv Hvalm.1.1
      rw [stOf_cfg, memOf_cfgOf] at h2
      have h1 : GMap.size (cfgOf m).ids < 2 ^ 62 := Hvalm.1.2.2
      show (GMap.size m.ids : Int) ≤ _
      rw [h2]; omega
    · obtain ⟨hV, hVO, hL, hLN, hAL⟩ := Hcs
      refine ⟨.inl HcsWf, hV.nodup_iff.2 (GMap.NoDup_elements _),
        hVO.nodup_iff.2 (GMap.NoDup_elements _), hL.nodup_iff.2 (GMap.NoDup_elements _),
        hLN.nodup_iff.2 (GMap.NoDup_elements _), fun h => ?_⟩
      rw [hAL]
      have hO : m.votersOutgoing = ∅ := by rw [← cc_listToSet_of_perm hVO, h]; rfl
      exact (Hvalm.1.1.2.2.2 hO).2
  · obtain ⟨hV, hVO, hL, hLN, hAL⟩ := Hcs
    have hE : GMap.elements (∅ : GSet w64) ≡ₚ ([] : List w64) := by
      refine (List.perm_ext_iff_of_nodup (GMap.NoDup_elements _) List.nodup_nil).2 ?_
      intro k
      rw [GMap.elem_of_elements]
      simp only [List.not_mem_nil, iff_false]
      exact GMap.not_elem_of_empty _
    have h1 : csm.Voters' = [] := List.Perm.eq_nil (hV.trans hE)
    have h2 : csm.VotersOutgoing' = [] := List.Perm.eq_nil (hVO.trans hE)
    have h3 : csm.Learners' = [] := List.Perm.eq_nil (hL.trans hE)
    have h4 : csm.LearnersNext' = [] := List.Perm.eq_nil (hLN.trans hE)
    have h5 : csm.AutoLeave' = false := hAL
    have hok : ConfStateOk csm := ⟨.inr ⟨h1, h2, h3, h4⟩, by rw [h1]; exact List.nodup_nil,
      by rw [h2]; exact List.nodup_nil, by rw [h3]; exact List.nodup_nil,
      by rw [h4]; exact List.nodup_nil, fun _ => h5⟩
    refine ⟨?_, ?_, hok⟩
    all_goals rw [h1, h2, h3, h4]
    · rw [h5, stOf_simple]
      simp [restoreM, restoreSimpleOps, restoreInCC, simpleFold]
    · show (GMap.size ((∅ : GSet w64) ∪ ∅ ∪ ∅ ∪ ∅) : Int) ≤ _
      rw [GMap.union_empty_r_L, GMap.union_empty_r_L, GMap.union_empty_r_L, GMap.size_empty]
      decide

/-- (session bp8) The tracker's `CCGood`, in either case of `restart_tracker`'s premise. -/
theorem restart_ccGood (m : Membership)
    (H : (memValid m ∧ W64 0 ∉ m.ids ∧ ∀ k, k ∈ m.learnersNext → k ∉ m.voters) ∨
      m = Membership.simple ∅) : CCGood (stOf m) := by
  rcases H with ⟨Hvalm, -⟩ | rfl
  · exact Hvalm.2
  · rw [stOf_simple]; exact ccGood_cfgState _

end pure

end ApiImpl
end EtcdGrove
end Perennial
