/- A promotion reuses the live record. Its context supplies an ID and a
   promotion flag, and need not carry the current attributes or peer URLs. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.ChangeRoles

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter
open go_etcd_io.raft.v3

variable {V L : GSet w64} {mem : GMap w64 apply.MemberM}

theorem HasRoles.promote (hr : HasRoles mem V L) (i : w64) (m : apply.MemberM) :
    HasRoles (<[i := {m with isLearner := false}]> mem) (<[i := ()]> V) (GMap.delete i L) := by
  constructor
  · intro k
    rw [GMap.elem_of_gset]
    by_cases he : i = k
    · subst k; simp
    · rw [GMap.lookup_insert_ne _ _ he, GMap.lookup_insert_ne _ _ he, ← GMap.elem_of_gset, hr.1]
  · intro k
    rw [GMap.elem_of_gset]
    by_cases he : i = k
    · subst k; simp
    · rw [GMap.lookup_delete_ne _ he, GMap.lookup_insert_ne _ _ he, ← GMap.elem_of_gset, hr.2]

variable [GooseExts] {r : apply.RestM} {removed : List w64}

/-- Go ignores a promotion if the member is absent. In particular, no
    placeholder record can be installed from the promotion context. -/
theorem promote_absent (cc : ConfChangeM) (ht : cc.type = W32 0)
    (hp : membership.ccIsPromote cc.context = true)
    (hm : r.mem !! cc.nodeId = none) (v3 : Bool) : ccRest v3 cc r = r := by
  simp [ccRest, ht, hp, hm]

/-- A retry after a successful promotion finds a voter. Validation rejects
    the request and Raft receives the no-op change. -/
theorem MemberImage.promote_voter (hi : MemberImage r removed)
    (cc : ConfChangeM) (ht : cc.type = W32 0)
    (hp : membership.ccIsPromote cc.context = true)
    {urls : List GoString} {xs : List View}
    (hs : Tracks r.mem ((cc.nodeId, urls, false) :: xs))
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    membership.ccValidOn r.bk cc = false ∧ ccRest true cc r = r ∧
    Membership.applyChange (.v1 (membership.ccRaftEff r.bk cc)) ⟨V, ∅, L, ∅, false⟩ =
      some ⟨V, ∅, L, ∅, false⟩ := by
  obtain ⟨m, hm, he⟩ := hs.extra
  have hl : m.isLearner = false := congrArg (fun v : View => v.2.2) he
  have hf : membership.ccValidOn r.bk cc = false := by
    cases h : membership.ccValidOn r.bk cc with
    | false => rfl
    | true =>
      have hh := (hi.promotion_valid_iff cc ht hp hm).mp h
      rw [hl] at hh
      cases hh
  exact ⟨hf, rejected_change cc hf hv⟩

/-- One reduction rule for both the committed entry and its replay proof. -/
theorem MemberImage.ccRest_promote (hi : MemberImage r removed)
    (cc : ConfChangeM) (ht : cc.type = W32 0)
    (hp : membership.ccIsPromote cc.context = true)
    (hv : membership.ccValidOn r.bk cc = true)
    {m : apply.MemberM} (hm : r.mem !! cc.nodeId = some m) :
    ccRest true cc r =
      ({ r with mem := r.mem.insert cc.nodeId {m with isLearner := false} } : apply.RestM).putIn
        go!"members" (apply.memberKey cc.nodeId) (apply.memberEnc {m with isLearner := false}) := by
  have hex : (r.mem !! cc.nodeId).isSome = true := by rw [hm]; rfl
  have hs : membership.ccSaved cc r.mem = {m with isLearner := false} := by
    simp only [membership.ccSaved, hp, ↓reduceIte, hm, Option.getD_some]
    rw [(hi.valid _ _ hm).1]
  rw [ccRest, ite_eq_left ⟨rfl, hv⟩, ite_eq_left ⟨Or.inl ht, Or.inr hex⟩, hs]

/-- At the matched prefix, validation reads the learner bit out of the
    backend. The write preserves the complete record except for that bit. -/
theorem MemberImage.promote_step (hi : MemberImage r removed) (hr : HasRoles r.mem V L)
    (cc : ConfChangeM) (ht : cc.type = W32 0) (hn : cc.nodeId ≠ W64 0)
    (hp : membership.ccIsPromote cc.context = true)
    {urls : List GoString} {xs : List View}
    (hs : Tracks r.mem ((cc.nodeId, urls, true) :: xs))
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    MemberImage (ccRest true cc r) removed ∧
    Tracks (ccRest true cc r).mem ((cc.nodeId, urls, false) :: xs) ∧
    HasRoles (ccRest true cc r).mem (<[cc.nodeId := ()]> V) (GMap.delete cc.nodeId L) ∧
    Membership.applyChange (.v1 (membership.ccRaftEff r.bk cc)) ⟨V, ∅, L, ∅, false⟩ =
      some ⟨<[cc.nodeId := ()]> V, ∅, GMap.delete cc.nodeId L, ∅, false⟩ := by
  obtain ⟨m, hm, he⟩ := hs.extra
  change r.mem !! cc.nodeId = some m at hm
  have hl : m.isLearner = true := congrArg (fun v : View => v.2.2) he
  have hok := (hi.promotion_valid_iff cc ht hp hm).mpr hl
  have hin := (hr.2 cc.nodeId).mpr ⟨m, hm, hl⟩
  obtain ⟨hid, hu, hcanon⟩ := hi.valid _ _ hm
  have hf : cc.nodeId ∉ removed := by
    intro h
    rw [hi.disjoint _ h] at hm
    cases hm
  have hsave := hi.save {m with isLearner := false} hu hcanon
    (show m.id ∉ removed by rw [hid]; exact hf)
  rw [show ({m with isLearner := false} : apply.MemberM).id = cc.nodeId from hid] at hsave
  rw [hi.ccRest_promote cc ht hp hok hm, membership.ccRaftEff, ite_eq_left hok]
  refine ⟨?_, hs.promote hm, hr.promote _ _, Membership.applyChange_promote cc ht hn hin hv⟩
  rw [hid]
  exact hsave

/-- A committed promotion above the replay cutoff preserves the member's
    peer URLs and moves its ID from Raft's learners to its voters. -/
theorem promote_entry [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {urls : List GoString} {xs : List View}
    (c0 : w64) (boot : List EntryM) (pre tail : List EntryModel) (e : EntryModel) (cc : ConfChangeM)
    (hidx : srvIdxOkW (W64 0) pre) (hty : e.typ = W32 1)
    (hdec : ccDecodeV1 e.data = some cc) (habove : uint.Z c0 < uint.Z e.index)
    (ht : cc.type = W32 0) (hn : cc.nodeId ≠ W64 0)
    (hc : membership.ccContextOf cc.context = some (cc.nodeId, true))
    (hs : Tracks (restModel c0 boot pre).mem ((cc.nodeId, urls, true) :: xs))
    (hi : MemberImage (restModel c0 boot pre) removed)
    (hr : HasRoles (restModel c0 boot pre).mem V L)
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    let post := restModel c0 boot (pre ++ [e])
    MemberImage post removed ∧
    Tracks post.mem ((cc.nodeId, urls, false) :: xs) ∧
    HasRoles post.mem (<[cc.nodeId := ()]> V) (GMap.delete cc.nodeId L) ∧
    (ConfDecision.ofRule (srvRule c0 boot (((pre ++ e :: tail).map EntryModel.toLE).take pre.length)
      ⟨V, ∅, L, ∅, false⟩ e.toLE)).step ⟨V, ∅, L, ∅, false⟩ =
      some ⟨<[cc.nodeId := ()]> V, ∅, GMap.delete cc.nodeId L, ∅, false⟩ := by
  have he : restModel c0 boot (pre ++ [e]) = ccRest true cc (restModel c0 boot pre) := by
    rw [restModel_append, restEntry, ite_eq_right (show e.typ ≠ W32 0 by
      rw [hty]; exact (by decide : (W32 1 : w32) ≠ W32 0)), hdec, decide_eq_true habove]
  dsimp only
  rw [he, srvRule_cc_at c0 boot pre e tail cc hty hdec (withIdx_toLE pre hidx)]
  exact hi.promote_step hr cc ht hn (membership.ccIsPromote_of _ _ _ hc) hs hv

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
