/- The learner operation at its committed log prefix. The checked deployment
   reserves one place for the new member and either of its peer addresses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.ChangeRoles

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter
open go_etcd_io.raft.v3

variable {V L : GSet w64} {mem : GMap w64 apply.MemberM}

/-- Saving a fresh learner preserves the voter set. -/
theorem HasRoles.addLearner (hr : HasRoles mem V L) (m : apply.MemberM)
    (hf : mem !! m.id = none) (hl : m.isLearner = true) :
    HasRoles (<[m.id := m]> mem) V (<[m.id := ()]> L) := by
  constructor
  · intro i
    rw [hr.1]
    by_cases he : m.id = i
    · subst i; simp [hf, hl]
    · rw [GMap.lookup_insert_ne _ _ he]
  · intro i
    rw [GMap.elem_of_gset]
    by_cases he : m.id = i
    · subst i; simp [hl]
    · rw [GMap.lookup_insert_ne _ _ he, GMap.lookup_insert_ne _ _ he, ← GMap.elem_of_gset, hr.2]

/-- Raft counts the union of voters and learners. The checked response
    contains each ID once, irrespective of its role. -/
theorem Tracks.role_count {xs : List View} (hs : Tracks mem xs) (hr : HasRoles mem V L) :
    GMap.size (V ∪ L : GSet w64) = xs.length := by
  have he : (V ∪ L : GSet w64) = GMap.listToSet (xs.map Prod.fst) := by
    apply GMap.set_eq
    intro i
    rw [GMap.elem_of_union, GMap.elem_of_list_to_set, ← hs.keys, hr.1, hr.2]
    cases hm : mem !! i with
    | none => simp
    | some m => cases hl : m.isLearner <;> simp [hl]
  rw [he, GMap.size_list_to_set _ hs.distinct, List.length_map]

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] {r : apply.RestM} {removed : List w64}

/-- The learner flag is supplied by the decoded proposal. Validation checks
    the ID against both buckets and the URLs against the initial voters. -/
theorem MemberImage.add_learner_step {d : Deployment} (hd : d.WellFormed) (hw : d.hasMembership)
    {a : GoString} (ha : a = d.joining.peer ∨ a = d.joining.next)
    (cc : ConfChangeM) (ht : cc.type = W32 3) (hn : cc.nodeId ≠ W64 0)
    (hc : membership.ccContextOf cc.context = some (cc.nodeId, false))
    (hu : (membership.ccMemberOf cc.context).peerURLs = [go!"http://" ++ a])
    (hl : (membership.ccMemberOf cc.context).isLearner = true)
    (hs : Tracks r.mem (d.members.map (initialMemberView d)))
    (hf : r.mem !! cc.nodeId = none) (hnr : cc.nodeId ∉ removed)
    (hi : MemberImage r removed) (hr : HasRoles r.mem V L)
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    MemberImage (ccRest true cc r) removed ∧
    Tracks (ccRest true cc r).mem
      ((cc.nodeId, [go!"http://" ++ a], true) :: d.members.map (initialMemberView d)) ∧
    HasRoles (ccRest true cc r).mem V (<[cc.nodeId := ()]> L) ∧
    Membership.applyChange (.v1 (membership.ccRaftEff r.bk cc)) ⟨V, ∅, L, ∅, false⟩ =
      some ⟨V, ∅, <[cc.nodeId := ()]> L, ∅, false⟩ := by
  have hok := hi.add_learner_valid hd hw ha cc ht
    (membership.ccIsPromote_of _ _ _ hc) hu hs hf hnr
  have hs' := hs.add (membership.ccMemberAt cc) hf
  have hr' := hr.addLearner (membership.ccMemberAt cc) hf hl
  have hsize := hs'.role_count hr'
  have hcap := (hd.joining hw).1
  rw [List.length_cons, List.length_map] at hsize
  unfold typed.maxMembers at hcap
  have hview : view (membership.ccMemberAt cc) = (cc.nodeId, [go!"http://" ++ a], true) := by
    change (cc.nodeId, (membership.ccMemberOf cc.context).peerURLs,
      (membership.ccMemberOf cc.context).isLearner) = _
    rw [hu, hl]
  rw [hview] at hs'
  rw [ccRest_add cc r (Or.inr ht) (membership.ccIsPromote_of _ _ _ hc) hok,
    membership.ccRaftEff, ite_eq_left hok]
  refine ⟨hi.save (membership.ccMemberAt cc) (ccMemberAt_utf8Ok cc hc)
    (membership.ccMemberAt_peerCanon cc) hnr, hs', hr', ?_⟩
  refine Membership.applyChange_addLearner cc ht hn ?_ hv ?_
  · rw [hr.1, hf]; simp
  · change GMap.size (V ∪ (<[(membership.ccMemberAt cc).id := ()]> L) : GSet w64) < 2 ^ 62
    omega

/-- Apply the learner add to the same prefix used by Raft's decision rule.
    The success case requires a fresh, nonzero ID and a reserved peer URL. -/
theorem add_learner_entry
    {d : Deployment} (hd : d.WellFormed) (hw : d.hasMembership)
    {a : GoString} (ha : a = d.joining.peer ∨ a = d.joining.next)
    (c0 : w64) (boot : List EntryM) (pre tail : List EntryModel) (e : EntryModel) (cc : ConfChangeM)
    (hidx : srvIdxOkW (W64 0) pre) (hty : e.typ = W32 1)
    (hdec : ccDecodeV1 e.data = some cc) (habove : uint.Z c0 < uint.Z e.index)
    (ht : cc.type = W32 3) (hn : cc.nodeId ≠ W64 0)
    (hc : membership.ccContextOf cc.context = some (cc.nodeId, false))
    (hu : (membership.ccMemberOf cc.context).peerURLs = [go!"http://" ++ a])
    (hl : (membership.ccMemberOf cc.context).isLearner = true)
    (hs : Tracks (restModel c0 boot pre).mem (d.members.map (initialMemberView d)))
    (hf : (restModel c0 boot pre).mem !! cc.nodeId = none) (hnr : cc.nodeId ∉ removed)
    (hi : MemberImage (restModel c0 boot pre) removed)
    (hr : HasRoles (restModel c0 boot pre).mem V L)
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    let post := restModel c0 boot (pre ++ [e])
    MemberImage post removed ∧
    Tracks post.mem ((cc.nodeId, [go!"http://" ++ a], true) :: d.members.map (initialMemberView d)) ∧
    HasRoles post.mem V (<[cc.nodeId := ()]> L) ∧
    (ConfDecision.ofRule (srvRule c0 boot (((pre ++ e :: tail).map EntryModel.toLE).take pre.length)
      ⟨V, ∅, L, ∅, false⟩ e.toLE)).step ⟨V, ∅, L, ∅, false⟩ =
      some ⟨V, ∅, <[cc.nodeId := ()]> L, ∅, false⟩ := by
  have he : restModel c0 boot (pre ++ [e]) = ccRest true cc (restModel c0 boot pre) := by
    rw [restModel_append, restEntry, ite_eq_right (show e.typ ≠ W32 0 by
      rw [hty]; exact (by decide : (W32 1 : w32) ≠ W32 0)), hdec, decide_eq_true habove]
  dsimp only
  rw [he, srvRule_cc_at c0 boot pre e tail cc hty hdec (withIdx_toLE pre hidx)]
  exact hi.add_learner_step hd hw ha cc ht hn hc hu hl hs hf hnr hr hv

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
