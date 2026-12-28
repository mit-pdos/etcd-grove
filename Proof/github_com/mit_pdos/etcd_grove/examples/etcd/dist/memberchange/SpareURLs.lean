/- Kind 25 updates only a spare member. The two spare addresses are reserved
   before any add, even when the worker elects never to start the learner. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.MemberImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.MemberReplies

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter

open Iris Iris.Std

variable {d : Deployment} {a : GoString}

/-- Swapping the peer and alternate address does not affect freshness. -/
theorem spare_not_founder (hd : d.WellFormed) (hw : d.hasMembership)
    (ha : a = d.joining.peer ∨ a = d.joining.next)
    {m : Member} (hm : m ∈ d.members) : go!"http://" ++ a ≠ go!"http://" ++ m.peer := by
  have hj := (hd.joining hw).2.2.2.2
  have hp : m.peer ∈ d.addrs :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, hm, m.peer_mem_addrs⟩)
  have hs : a ∈ d.joining.addrs := by
    rcases ha with rfl | rfl <;> simp [Joining.addrs]
  intro he
  exact (List.nodup_append.mp hj).2.2 _ hp _ hs (List.append_cancel_left he).symm

private theorem Tracks.founder_urls {mem : GMap w64 apply.MemberM}
    (h : Tracks mem (d.members.map (initialMemberView d)))
    {k : w64} {x : apply.MemberM} (hx : mem !! k = some x) :
    ∃ m ∈ d.members, x.peerURLs = [go!"http://" ++ m.peer] ∧ x.isLearner = false := by
  have hk := (h.keys k).mp (by simp [hx])
  obtain ⟨v, hv, he⟩ := List.mem_map.mp hk
  have he' := h.values v hv
  rw [he, hx, Option.map_some, Option.some.injEq] at he'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
  exact ⟨m, hm, congrArg (fun z => z.2.1) he', congrArg (fun z => z.2.2) he'⟩

variable [GooseExts] {r : apply.RestM} {removed : List w64}

/-- After removing the extra ID from the validation map, the remaining
    records all have the initial voters' URLs and roles. -/
theorem MemberImage.other_members (hi : MemberImage r removed)
    {id : w64} {urls : List GoString} {learner : Bool}
    (ht : Tracks r.mem ((id, urls, learner) :: d.members.map (initialMemberView d)))
    {k : w64} {v : List GoString × Bool}
    (hk : (membership.membersOfBk r.bk).1 !! k = some v) (hne : id ≠ k) :
    ∃ m ∈ d.members, v = ([go!"http://" ++ m.peer], false) := by
  rw [hi.read] at hk
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
  have hx' : (r.mem.delete id) !! k = some x := by rw [GMap.lookup_delete_ne _ hne, hx]
  obtain ⟨m, hm, hu, hl⟩ := ht.remove.founder_urls hx'
  exact ⟨m, hm, by rw [hu, hl]⟩

/-- ValidateConfigurationChange checks every member other than the one
    being updated. Neither spare URL can conflict in that check. -/
theorem MemberImage.update_url_free (hi : MemberImage r removed)
    (hd : d.WellFormed) (hw : d.hasMembership) (ha : a = d.joining.peer ∨ a = d.joining.next)
    {id : w64} {urls : List GoString} {learner : Bool}
    (ht : Tracks r.mem ((id, urls, learner) :: d.members.map (initialMemberView d))) :
    ¬ membership.urlTaken ((membership.membersOfBk r.bk).1.delete id) (go!"http://" ++ a) := by
  rintro ⟨k, v, hk, hu⟩
  by_cases he : id = k
  · subst k; rw [GMap.lookup_delete] at hk; cases hk
  rw [GMap.lookup_delete_ne _ he] at hk
  obtain ⟨m, hm, rfl⟩ := hi.other_members ht hk he
  exact spare_not_founder hd hw ha hm (List.mem_singleton.mp hu)

private theorem MemberImage.live_record (hi : MemberImage r removed)
    {k : w64} {m : apply.MemberM} (hm : r.mem !! k = some m) :
    ((membership.membersOfBk r.bk).2 !! k).getD false = false ∧
    (membership.membersOfBk r.bk).1 !! k = some (m.peerURLs, m.isLearner) := by
  have hn : k ∉ removed := by
    intro hr
    rw [hi.disjoint _ hr] at hm
    cases hm
  exact ⟨by rw [hi.read_removed, ite_eq_right hn]; rfl, by rw [hi.read, hm]; rfl⟩

/-- Promotion validates against the current flag. A duplicate promotion of
    a voter therefore fails even though its context still decodes. -/
theorem MemberImage.promotion_valid_iff (hi : MemberImage r removed)
    (cc : ConfChangeM) (hty : cc.type = W32 0)
    (hp : membership.ccIsPromote cc.context = true)
    {m : apply.MemberM} (hm : r.mem !! cc.nodeId = some m) :
    membership.ccValidOn r.bk cc = true ↔ m.isLearner = true := by
  classical
  obtain ⟨hr, hv⟩ := hi.live_record hm
  simp [membership.ccValidOn, membership.ccValidM, hr, hty, hp, hv]

/-- Removal accepts a live learner or voter. Proving a voter remains in
    the configuration is a separate obligation of the proposer. -/
theorem MemberImage.remove_valid (hi : MemberImage r removed)
    (cc : ConfChangeM) (hty : cc.type = W32 1)
    {m : apply.MemberM} (hm : r.mem !! cc.nodeId = some m) :
    membership.ccValidOn r.bk cc = true := by
  classical
  obtain ⟨hr, hv⟩ := hi.live_record hm
  simp [membership.ccValidOn, membership.ccValidM, hr, hty, hv]

/-- At the prefix with the spare present, the proposed URL update validates.
    This premise on the prefix is essential when reasoning about WAL replay. -/
theorem MemberImage.update_valid (hi : MemberImage r removed)
    (hd : d.WellFormed) (hw : d.hasMembership) (ha : a = d.joining.peer ∨ a = d.joining.next)
    (cc : ConfChangeM) (hty : cc.type = W32 2)
    (hu : (membership.ccMemberOf cc.context).peerURLs = [go!"http://" ++ a])
    {urls : List GoString} {learner : Bool}
    (ht : Tracks r.mem ((cc.nodeId, urls, learner) :: d.members.map (initialMemberView d))) :
    membership.ccValidOn r.bk cc = true := by
  classical
  obtain ⟨m, hm, _⟩ := ht.extra
  change r.mem !! cc.nodeId = some m at hm
  obtain ⟨hr, hv⟩ := hi.live_record hm
  unfold membership.ccValidOn
  apply decide_eq_true
  unfold membership.ccValidM
  refine ⟨hr, ?_⟩
  rw [hty, ite_eq_right (by intro h; cases h),
    ite_eq_right (by intro h; cases h), ite_eq_left rfl]
  refine ⟨by rw [hv]; rfl, ?_⟩
  intro u h
  rw [hu, List.mem_singleton] at h
  subst u
  exact hi.update_url_free hd hw ha ht

/-- Before adding the spare, there is no live learner. With a fresh ID
    neither URL conflicts and the one-learner limit admits the request. -/
theorem MemberImage.add_learner_valid (hi : MemberImage r removed)
    (hd : d.WellFormed) (hw : d.hasMembership) (ha : a = d.joining.peer ∨ a = d.joining.next)
    (cc : ConfChangeM) (hty : cc.type = W32 3)
    (hp : membership.ccIsPromote cc.context = false)
    (hu : (membership.ccMemberOf cc.context).peerURLs = [go!"http://" ++ a])
    (ht : Tracks r.mem (d.members.map (initialMemberView d)))
    (hf : r.mem !! cc.nodeId = none) (hn : cc.nodeId ∉ removed) :
    membership.ccValidOn r.bk cc = true := by
  classical
  unfold membership.ccValidOn
  apply decide_eq_true
  unfold membership.ccValidM
  refine ⟨by rw [hi.read_removed, ite_eq_right hn]; rfl, ?_⟩
  rw [hty, ite_eq_right (by intro h; cases h),
    ite_eq_right (by intro h; cases h), ite_eq_right (by intro h; cases h)]
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right (by simp [hp])]
  refine ⟨by rw [hi.read, hf]; rfl, ?_, ?_⟩
  · rintro u h ⟨k, v, hk, hmem⟩
    rw [hu, List.mem_singleton] at h
    subst u
    rw [hi.read] at hk
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨m, hm, he, _⟩ := ht.founder_urls hx
    change go!"http://" ++ a ∈ x.peerURLs at hmem
    rw [he] at hmem
    exact spare_not_founder hd hw ha hm (List.mem_singleton.mp hmem)
  · intro _ k pus hk
    rw [hi.read] at hk
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨_, _, _, hl⟩ := ht.founder_urls hx
    have h : x.isLearner = true := congrArg Prod.snd he
    rw [hl] at h
    cases h

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
