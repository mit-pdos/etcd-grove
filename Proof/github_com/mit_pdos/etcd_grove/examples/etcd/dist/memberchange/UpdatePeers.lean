/- The postcondition of UpdateRaftAttributes and the matching member save.
   The request contributes only the new peer URLs. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.ReplayWrites
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange.Promote

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter
open go_etcd_io.raft.v3

variable [GooseExts] {V L : GSet w64} {r : apply.RestM} {removed : List w64}

/-- The backend callback saves the member from the cluster map with the
    supplied peer slice. This holds for any number of URLs. -/
theorem MemberImage.save_peers (hi : MemberImage r removed) (i : w64)
    (pu : GoSlice) (urls : List GoString) (hl : (r.mem !! i).isSome)
    (hu : ∀ u ∈ urls, utf8Valid u) (hp : pu = slice.nil → urls = []) :
    let saved := ((r.mem !! i).getD default).withPeers pu urls
    MemberImage ⟨apply.bkPut r.bk go!"members" (apply.memberKey i) (apply.memberEnc saved),
      membership.updatePeers r.mem i pu urls⟩ removed := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨hid, hv, _⟩ := hi.valid i m hm
  have hf : m.id ∉ removed := by
    rw [hid]
    intro h
    rw [hi.disjoint i h] at hm
    cases hm
  have hsave := hi.save (m.withPeers pu urls) ⟨hv.1, hu, hv.2.2⟩
    (fun h => hp (of_decide_eq_true h)) hf
  rw [show (m.withPeers pu urls).id = i from hid] at hsave
  simp only [membership.updatePeers, hm, Option.getD_some]
  exact hsave

/-- A spare URL update in the workload validates at the current prefix,
    writes the matching backend record, and keeps both Raft sets intact.
    The URL in the response changes for a learner and for a voter alike. -/
theorem MemberImage.update_step [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (hi : MemberImage r removed) (hr : HasRoles r.mem V L)
    {d : Deployment} (hd : d.WellFormed) (hw : d.hasMembership)
    {a : GoString} (ha : a = d.joining.peer ∨ a = d.joining.next)
    (cc : ConfChangeM) (ht : cc.type = W32 2)
    (hc : membership.ccContextOf cc.context = some (cc.nodeId, false))
    (hu : (membership.ccMemberOf cc.context).peerURLs = [go!"http://" ++ a])
    (pu : GoSlice) (hn : pu ≠ slice.nil)
    {urls : List GoString} {learner : Bool}
    (hs : Tracks r.mem ((cc.nodeId, urls, learner) :: d.members.map (initialMemberView d)))
    (hv : Membership.Valid ⟨V, ∅, L, ∅, false⟩) :
    let next := [go!"http://" ++ a]
    let saved := ((r.mem !! cc.nodeId).getD default).withPeers pu next
    let mem := membership.updatePeers r.mem cc.nodeId pu next
    membership.ccValidOn r.bk cc = true ∧
    MemberImage ⟨apply.bkPut r.bk go!"members" (apply.memberKey cc.nodeId)
      (apply.memberEnc saved), mem⟩ removed ∧
    Tracks mem ((cc.nodeId, next, learner) :: d.members.map (initialMemberView d)) ∧
    HasRoles mem V L ∧
    Membership.applyChange (.v1 (membership.ccRaftEff r.bk cc)) ⟨V, ∅, L, ∅, false⟩ =
      some ⟨V, ∅, L, ∅, false⟩ := by
  have hok := hi.update_valid hd hw ha cc ht hu hs
  obtain ⟨m, hm, _⟩ := hs.extra
  change r.mem !! cc.nodeId = some m at hm
  have hutf := (ccMemberAt_utf8Ok cc hc).2.1
  rw [membership.ccMemberAt] at hutf
  simp only [hu] at hutf
  refine ⟨hok, hi.save_peers _ pu _ (by rw [hm]; rfl) hutf (fun h => (hn h).elim), ?_,
    (Overwrites.peers _ pu _).roles hr, ?_⟩
  · simp only [membership.updatePeers, hm]
    exact hs.update hm pu _
  · rw [membership.ccRaftEff, ite_eq_left hok]
    exact Membership.applyChange_keepRoles cc (.inr ht) hv

variable {f : MemberMap → MemberMap}

omit [GooseExts] in
/-- At a validated update, Go saves the new record and repeats the same
    memory write on replay. -/
theorem ReplayClosed.update (h : ReplayClosed f r.mem) (id : w64) (pu : GoSlice)
    (urls : List GoString) :
    ReplayClosed ((fun s => membership.updatePeers s id pu urls) ∘ f)
      (membership.updatePeers r.mem id pu urls) :=
  h.write (Overwrites.peers id pu urls)

theorem ReplayClosed.publish (h : ReplayClosed f r.mem) (a : apply.MemberAttrModel) :
    ReplayClosed (memUpd a ∘ f) (apply.restUpdateAttrs true a r).mem := by
  have he : (apply.restUpdateAttrs true a r).mem = memUpd a r.mem := by
    unfold apply.restUpdateAttrs memUpd
    cases r.mem.lookup a.memberID <;> rfl
  rw [he]
  exact h.write (Overwrites.publish a)

theorem ReplayClosed.cc_add (h : ReplayClosed f r.mem) (cc : ConfChangeM)
    (ht : cc.type = W32 0 ∨ cc.type = W32 3)
    (hp : membership.ccIsPromote cc.context = false)
    (hv : membership.ccValidOn r.bk cc = true)
    (hf : ∀ s, (f s) !! cc.nodeId = s !! cc.nodeId) :
    ReplayClosed f (ccRest true cc r).mem := by
  rw [ccRest_add cc r ht hp hv, apply.RestM.putIn_mem]
  exact h.add _ _ hf

theorem ReplayClosed.cc_remove (h : ReplayClosed f r.mem) (cc : ConfChangeM)
    (ht : cc.type = W32 1) (hv : membership.ccValidOn r.bk cc = true) :
    ReplayClosed f (ccRest true cc r).mem := by
  rw [ccRest_remove cc r ht hv, apply.RestM.putIn_mem, apply.RestM.delIn_mem]
  exact h.remove _

theorem ReplayClosed.cc_promote (h : ReplayClosed f r.mem) (hi : MemberImage r removed)
    (cc : ConfChangeM) (ht : cc.type = W32 0)
    (hp : membership.ccIsPromote cc.context = true)
    (hv : membership.ccValidOn r.bk cc = true)
    {m : apply.MemberM} (hm : r.mem !! cc.nodeId = some m) :
    ReplayClosed f (ccRest true cc r).mem := by
  rw [hi.ccRest_promote cc ht hp hv hm, apply.RestM.putIn_mem]
  exact h.promote _ _ hm

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
