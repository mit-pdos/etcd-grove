-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/MembershipChanges.lean` (etc/copy-part.py; rerun it, do not edit).
/- The single-change laws for a non-joint Raft configuration with learners. -/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiView

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI go_etcd_io.raft.v3

variable [GooseExts]

/-- The non-joint configuration with voters V and learners L. -/
def Membership.withLearners (V L : GSet w64) : Membership := ⟨V, ∅, L, ∅, false⟩

private theorem apply_single {V L V' L' : GSet w64} (m : ConfChangeM)
    (hs : simpleM [⟨m.type, m.nodeId⟩] (cfgState V L) = some (cfgState V' L'))
    (hb : GMap.size (V' ∪ L' : GSet w64) < 2 ^ 62) :
    Membership.applyChange (.v1 m) (.withLearners V L) = some (.withLearners V' L') := by
  have hst : ApiImpl.stOf (.withLearners V L) = cfgState V L := cfgStateC_simple V L
  have hi : (cfgState V' L').cfg.ids = V' ∪ L' := by
    change (CfgM.simple V' L').voters ∪ L' = _
    rw [CfgM.voters_simple]
  unfold Membership.applyChange ApiImpl.memApply ccStepB ccV2Of
  simp only
  rw [hst, ccApplyM_single_simple, hs, Option.bind_some, hi, ite_eq_left hb]
  rfl

/-- The promoted node already has a progress record. Raft clears its learner flag
and moves its ID from learners to incoming voters. -/
private theorem simpleM_promote (V L : GSet w64) (id : w64)
    (hid : id ≠ W64 0) (hl : id ∈ L) (hd : ∀ k, k ∈ L → k ∉ V) :
    simpleM [addNodeCC id] (cfgState V L) =
      some (cfgState (<[id := ()]> V) (GMap.delete id L)) := by
  have hd' : ∀ k, k ∈ (GMap.delete id L : GSet w64) → k ∉ (<[id := ()]> V : GSet w64) := by
    intro k hk h
    rw [GMap.elem_of_gset] at hk
    by_cases he : id = k
    · subst k; rw [GMap.lookup_delete] at hk; cases hk
    rw [GMap.lookup_delete_ne _ he] at hk
    exact hd k ((GMap.elem_of_gset _ _).2 hk) ((gset_mem_insert V id k).1 h |>.resolve_left (Ne.symm he))
  have hflags : <[id := false]> (cfgFlags V L) =
      cfgFlags (<[id := ()]> V) (GMap.delete id L) := by
    have hdel : id ∉ (GMap.delete id L : GSet w64) := by
      rw [GMap.elem_of_gset, GMap.lookup_delete]; simp
    rw [← cfgFlags_insert_voter _ _ _ hdel, ← cfgFlags_delete_learner V L id (hd id hl),
      GMap.insert_delete_eq]
  have hmv : makeVoterM id (cfgState V L) =
      cfgState (<[id := ()]> V) (GMap.delete id L) := by
    have hp : id ∈ (cfgState V L).prs := (cfgFlags_mem V L id).2 (.inr hl)
    unfold makeVoterM
    rw [ite_eq_left hp]
    simp only [cfgState, cfgM, GMap.delete_empty, hflags]
  have happ : applyM [addNodeCC id] (cfgState V L) =
      some (cfgState (<[id := ()]> V) (GMap.delete id L)) := by
    have hid' : (addNodeCC id).NodeId' ≠ W64 0 := hid
    simp only [applyM, applyAll, applyOne, ite_eq_right hid', ↓reduceIte, Option.bind_some]
    rw [hmv, ite_eq_right (show (cfgState (<[id := ()]> V) (GMap.delete id L)).cfg.incoming ≠ ∅
      from gset_insert_ne_empty V id)]
  unfold simpleM
  rw [clearAutoLeave_cfgState, ite_eq_right (fun h => h (cfgInv_cfgState V L hd)),
    ite_eq_right (fun h => h rfl), happ]
  simp only
  rw [ite_eq_right (show ¬ SymdiffTooBig (cfgState V L).cfg.incoming
    (cfgState (<[id := ()]> V) (GMap.delete id L)).cfg.incoming from not_symdiffTooBig_insert V id)]
  simp [checkedM, cfgInv_cfgState _ _ hd']

variable {V L : GSet w64}

/-- Facts supplied by the current configuration, including Raft's bound on all
tracked progress records, not just the voters. -/
theorem Membership.withLearners_facts (hv : (Membership.withLearners V L).Valid) :
    V ≠ ∅ ∧ (∀ k, k ∈ L → k ∉ V) ∧ GMap.size (V ∪ L : GSet w64) < 2 ^ 62 := by
  unfold Membership.Valid ApiImpl.memValid at hv
  have hst : ApiImpl.stOf (.withLearners V L) = cfgState V L := cfgStateC_simple V L
  rw [hst] at hv
  refine ⟨hv.1.2.1, fun k hk => (hv.2.2.2.1 k hk).1, ?_⟩
  have hb := hv.1.2.2
  change GMap.size ((CfgM.simple V L).voters ∪ L : GSet w64) < 2 ^ 62 at hb
  rwa [CfgM.voters_simple] at hb

omit [GooseExts] in
private theorem mem_of_delete {id k : w64} {W : GSet w64}
    (h : k ∈ (GMap.delete id W : GSet w64)) : k ∈ W := by
  rw [GMap.elem_of_gset] at h ⊢
  by_cases he : id = k
  · subst k; rw [GMap.lookup_delete] at h; cases h
  rwa [GMap.lookup_delete_ne _ he] at h

/-- Promotion reuses a tracked ID, so it needs no fresh size bound. -/
theorem Membership.applyChange_promote (m : ConfChangeM)
    (ht : m.type = W32 0) (hn : m.nodeId ≠ W64 0) (hl : m.nodeId ∈ L)
    (hv : (Membership.withLearners V L).Valid) :
    Membership.applyChange (.v1 m) (.withLearners V L) =
      some (.withLearners (<[m.nodeId := ()]> V) (GMap.delete m.nodeId L)) := by
  obtain ⟨_, hd, hb⟩ := Membership.withLearners_facts hv
  apply apply_single
  · rw [ht]; exact simpleM_promote V L m.nodeId hn hl hd
  · apply Nat.lt_of_le_of_lt (GMap.subseteq_size _) hb
    apply (GMap.elem_of_subseteq _ _).2
    intro k hk
    rw [GMap.elem_of_union, gset_mem_insert] at hk
    rw [GMap.elem_of_union]
    rcases hk with (rfl | hk) | hk
    · exact .inr hl
    · exact .inl hk
    · exact .inr (mem_of_delete hk)

/-- Adding a learner keeps the voter quorum unchanged. -/
theorem Membership.applyChange_addLearner (m : ConfChangeM)
    (ht : m.type = W32 3) (hn : m.nodeId ≠ W64 0) (hV : m.nodeId ∉ V)
    (hv : (Membership.withLearners V L).Valid)
    (hb : GMap.size (V ∪ (<[m.nodeId := ()]> L) : GSet w64) < 2 ^ 62) :
    Membership.applyChange (.v1 m) (.withLearners V L) =
      some (.withLearners V (<[m.nodeId := ()]> L)) := by
  obtain ⟨hne, hd, _⟩ := Membership.withLearners_facts hv
  refine apply_single m ?_ hb
  rw [ht]
  exact simpleM_cfgState_addLearner V L m.nodeId hn hV hne hd

/-- Removing a member deletes its ID from whichever set contains it. -/
theorem Membership.applyChange_removeMember (m : ConfChangeM)
    (ht : m.type = W32 1) (hn : m.nodeId ≠ W64 0)
    (hremain : (GMap.delete m.nodeId V : GSet w64) ≠ ∅)
    (hv : (Membership.withLearners V L).Valid) :
    Membership.applyChange (.v1 m) (.withLearners V L) =
      some (.withLearners (GMap.delete m.nodeId V) (GMap.delete m.nodeId L)) := by
  obtain ⟨hne, hd, hb⟩ := Membership.withLearners_facts hv
  apply apply_single
  · by_cases hV : m.nodeId ∈ V
    · have hL : m.nodeId ∉ L := fun hl => hd _ hl hV
      rw [GMap.delete_notin _ _ (gset_lookup_none L _ hL)]
      exact simpleM_cfgState_removeVoter V L _ ht hn hV hremain hd
    · rw [GMap.delete_notin _ _ (gset_lookup_none V _ hV)]
      exact simpleM_cfgState_removeLearner V L _ ht hn hV hne hd
  · apply Nat.lt_of_le_of_lt (GMap.subseteq_size _) hb
    apply (GMap.elem_of_subseteq _ _).2
    intro k hk
    rw [GMap.elem_of_union] at hk ⊢
    exact hk.imp mem_of_delete mem_of_delete

/-- A validation failure (ID zero) and a URL update both preserve the tracker,
including any learners. -/
theorem Membership.applyChange_keepRoles (m : ConfChangeM)
    (h : m.nodeId = W64 0 ∨ m.type = W32 2)
    (hv : (Membership.withLearners V L).Valid) :
    Membership.applyChange (.v1 m) (.withLearners V L) = some (.withLearners V L) := by
  obtain ⟨hne, hd, hb⟩ := Membership.withLearners_facts hv
  refine apply_single m ?_ hb
  let c : ConfChangeSingleM := ⟨m.type, m.nodeId⟩
  have hskip : applyOne c (cfgState V L) = some (cfgState V L) := by
    unfold applyOne
    rcases h with h0 | ht
    · rw [ite_eq_left (show c.NodeId' = W64 0 from h0)]
    · simp [c, ht]
  have happ : applyM [c] (cfgState V L) = some (cfgState V L) := by
    simp only [applyM, applyAll, hskip, Option.bind_some]
    rw [ite_eq_right (by exact hne)]
  have hsd : ¬ SymdiffTooBig V V := by
    unfold SymdiffTooBig symdiffN
    rw [GMap.map_difference_diag, GMap.map_size_empty]
    decide
  change simpleM [c] _ = _
  unfold simpleM
  rw [clearAutoLeave_cfgState, ite_eq_right (fun h => h (cfgInv_cfgState V L hd)),
    ite_eq_right (fun h => h rfl), happ]
  simp only
  rw [ite_eq_right (show ¬ SymdiffTooBig (cfgState V L).cfg.incoming
    (cfgState V L).cfg.incoming from hsd)]
  simp [checkedM, cfgInv_cfgState V L hd]

end Perennial.EtcdGrove
