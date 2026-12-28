/- Recover both Raft roles from the member records at the recovered index.
   The order in which Go visits the bucket does not matter. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.MemberImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.MemberReplies
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter
open go_etcd_io.raft.v3

/-- The partition of the current member map in a non-joint configuration. -/
def HasRoles (mem : GMap w64 apply.MemberM) (V L : GSet w64) : Prop :=
  (∀ i, i ∈ V ↔ ∃ m, mem !! i = some m ∧ m.isLearner = false) ∧
  (∀ i, i ∈ L ↔ ∃ m, mem !! i = some m ∧ m.isLearner = true)

/-- Partition the same views that the membership writer checks in RPC replies. -/
theorem Tracks.hasRoles {mem : GMap w64 apply.MemberM} {xs : List View} (ht : Tracks mem xs) :
    HasRoles mem (GMap.listToSet ((xs.filter fun v => !v.2.2).map Prod.fst))
      (GMap.listToSet ((xs.filter fun v => v.2.2).map Prod.fst)) := by
  have role (f : Bool → Bool) (i : w64) :
      i ∈ GMap.listToSet ((xs.filter fun v => f v.2.2).map Prod.fst) ↔
        ∃ m, mem !! i = some m ∧ f m.isLearner = true := by
    rw [GMap.elem_of_list_to_set]
    constructor
    · intro h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      obtain ⟨hv, hf⟩ := List.mem_filter.mp hv
      obtain ⟨m, hm, he⟩ := Option.map_eq_some_iff.mp (ht.values v hv)
      subst v
      exact ⟨m, hm, hf⟩
    · rintro ⟨m, hm, hf⟩
      obtain ⟨v, hv, he⟩ := List.mem_map.mp ((ht.keys i).mp (by simp [hm]))
      have he' := ht.values v hv
      rw [he, hm, Option.map_some, Option.some.injEq] at he'
      exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, he' ▸ hf⟩, he⟩
  exact ⟨fun i => by simpa using role Bool.not i, role id⟩

variable [GooseExts] {r : apply.RestM} {removed : List w64} {V L : GSet w64}

/-- A restart reads the exact live voters and learners, including after a removal.
    Only the members bucket has to agree with the recovered prefix. -/
theorem MemberImage.confState (hi : MemberImage r removed) (hr : HasRoles r.mem V L)
    {D : backend.Data} (hD : (D.lookup go!"members").getD ∅ = (r.bk.lookup go!"members").getD ∅)
    {cs : ConfStateM} (hcs : v3ConfStateIs D cs) :
    confStateIs cs ⟨V, ∅, L, ∅, false⟩ := by
  obtain ⟨ms, hb, hnd, hv, hl, hvo, hln, hal⟩ := hcs
  rw [hD] at hb
  have roles (f : Bool → Bool) (S : GSet w64)
      (hs : ∀ i, i ∈ S ↔ ∃ m, r.mem !! i = some m ∧ f m.isLearner = true) :
      (ms.filter (fun m => f m.isLearner)).map (·.id) ≡ₚ GMap.elements S := by
    refine (List.perm_ext_iff_of_nodup (hnd.sublist (List.filter_sublist.map _))
      (GMap.NoDup_elements _)).2 ?_
    intro i
    rw [GMap.elem_of_elements, hs]
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hf⟩ := List.mem_filter.mp hm
      have he := (hb _ _).2 ⟨m, hm, rfl, rfl⟩
      rw [hi.stored] at he
      obtain ⟨x, hx, heq⟩ := Option.map_eq_some_iff.mp he
      exact ⟨x, hx, by rw [(apply.memberEnc_id_learner_holds _ _ heq).2]; exact hf⟩
    · rintro ⟨m, hm, hf⟩
      have he := hi.stored i
      rw [hm, Option.map_some] at he
      obtain ⟨x, hx, hk, heq⟩ := (hb _ _).1 he
      refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, (apply.memberKey_inj _ _ hk).symm⟩
      rwa [← (apply.memberEnc_id_learner_holds _ _ heq).2]
  have hempty : ([] : List w64) ≡ₚ GMap.elements (∅ : GSet w64) := by
    refine (List.perm_ext_iff_of_nodup List.nodup_nil (GMap.NoDup_elements _)).2 ?_
    intro i
    rw [GMap.elem_of_elements]
    exact iff_of_false List.not_mem_nil (GMap.not_elem_of_empty _)
  refine ⟨hv.trans (roles Bool.not V ?_), hvo ▸ hempty, hl.trans (roles id L hr.2),
    hln ▸ hempty, hal⟩
  simpa using hr.1

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
