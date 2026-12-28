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

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
