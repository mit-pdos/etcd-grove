/- Membership projection of a backend image. The static boot image is the
   empty-removal case. A successful removal changes both buckets at once.
   Reads recover the URLs and learner flags used by validation, and a removed
   ID cannot pass the initial removed-ID check again. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RecoverLoad
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberRoundTrip
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter

open JsonScan models_lab.jsoncodec

variable [GooseExts]

/-- Only the two buckets read by MustReadMembersFromBackend. Attribute
    publication can change a member's bytes without changing its Raft role. -/
structure MemberImage (r : apply.RestM) (removed : List w64) : Prop where
  decode : membership.membersDecode r.bk
  stored : ∀ i, ((r.bk.lookup go!"members").getD ∅).lookup (apply.memberKey i) =
    (r.mem !! i).map apply.memberEnc
  valid : ∀ i m, r.mem !! i = some m →
    m.id = i ∧ m.utf8Ok ∧ (m.peerNil = true → m.peerURLs = [])
  tombstones : ∀ k, (((r.bk.lookup go!"members_removed").getD ∅).lookup k).isSome ↔
    ∃ i ∈ removed, k = apply.memberKey i
  disjoint : ∀ i ∈ removed, r.mem !! i = none

namespace MemberImage

variable {r : apply.RestM} {removed : List w64}

theorem of_static (h : membership.clusterImageOk r.bk r.mem) : MemberImage r [] := by
  refine ⟨membership.clusterImageOk_membersDecode _ _ h, ?_, ?_, ?_, by simp⟩
  · intro i
    have hk := membership.clusterImageOk_key _ _ h i
    cases hm : r.mem !! i with
    | some m => exact (h.1 _ _ hm).2.1
    | none =>
      rw [hm] at hk
      exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hk)
  · intro i m hm
    exact ⟨(h.1 _ _ hm).1, (h.1 _ _ hm).2.2⟩
  · intro k
    rw [h.2.2.1 k]
    simp

/-- The actual backend decoder projects the live member map, even after
    peer changes, promotions or removals. -/
theorem read (h : MemberImage r removed) (i : w64) :
    (membership.membersOfBk r.bk).1 !! i =
      (r.mem !! i).map (fun m => (m.peerURLs, m.isLearner)) := by
  show (((r.bk.lookup go!"members").getD ∅).lookup (apply.memberKey i)).bind (fun v =>
    (membership.memDecodeT ⟨i, [], false, [], [], true⟩ v).map fun st =>
      (st.m.peerURLs, st.m.isLearner)) = _
  rw [h.stored]
  cases hm : r.mem !! i with
  | none => rfl
  | some m =>
    show (membership.memDecodeT ⟨i, [], false, [], [], true⟩
      (membership.memberEncB m.peerNil m)).map _ = _
    rw [membership.memDecodeT_encB]
    have hu := (h.valid i m hm).2.1.2.1
    have e : m.peerURLs.map (quoteDec · 0) = m.peerURLs := by
      conv => rhs; rw [← List.map_id m.peerURLs]
      exact List.map_congr_left (fun u h => quoteDec_utf8_0 u (hu u h))
    show some (m.peerURLs.map (quoteDec · 0), m.isLearner) = _
    rw [e]; rfl

theorem read_removed (h : MemberImage r removed) (i : w64) :
    (membership.membersOfBk r.bk).2 !! i = if i ∈ removed then some true else none :=
  membership.membersOf_decodeRm _ _ _ h.tombstones i

theorem reject_removed (h : MemberImage r removed) (cc : ConfChangeM)
    (hr : cc.nodeId ∈ removed) : membership.ccValidOn r.bk cc = false := by
  classical
  unfold membership.ccValidOn
  apply decide_eq_false
  intro hv
  have e := hv.1
  rw [h.read_removed, ite_eq_left hr] at e
  cases e

/-- A save under the member's own ID, whether it is newly added or its
    record is being updated. The backend must have admitted this ID. -/
theorem save (h : MemberImage r removed) (m : apply.MemberM)
    (hu : m.utf8Ok) (hp : m.peerNil = true → m.peerURLs = []) (hf : m.id ∉ removed) :
    MemberImage ⟨apply.bkPut r.bk go!"members" (apply.memberKey m.id) (apply.memberEnc m),
      r.mem.insert m.id m⟩ removed := by
  refine ⟨membership.membersDecode_putMember _ _ h.decode, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [apply.bkPut, GMap.lookup_insert, Option.getD_some]
    by_cases e : m.id = i
    · subst i; rw [GMap.lookup_insert, GMap.lookup_insert]; rfl
    · have he := mt (apply.memberKey_inj m.id i) e
      rw [GMap.lookup_insert_ne _ _ he, GMap.lookup_insert_ne _ _ e, h.stored]
  · intro i v hv
    change r.mem.insert m.id m !! i = some v at hv
    by_cases e : m.id = i
    · subst i
      rw [GMap.lookup_insert] at hv
      cases hv
      exact ⟨rfl, hu, hp⟩
    · rw [GMap.lookup_insert_ne _ _ e] at hv
      exact h.valid i v hv
  · intro k
    simp only [apply.bkPut, GMap.lookup_insert_ne _ _ (show go!"members" ≠ go!"members_removed" by decide)]
    exact h.tombstones k
  · intro i hi
    exact (GMap.lookup_insert_ne r.mem m (show m.id ≠ i from fun e => hf (e ▸ hi))).trans
      (h.disjoint i hi)

/-- MustDeleteMemberFromBackend deletes the record and writes its
    removed-ID marker in the same transaction. -/
theorem erase (h : MemberImage r removed) (id : w64) :
    MemberImage ⟨apply.bkPut (apply.bkDel r.bk go!"members" (apply.memberKey id))
      go!"members_removed" (apply.memberKey id) membership.removedVal,
      r.mem.delete id⟩ (id :: removed) := by
  have hne : go!"members" ≠ go!"members_removed" := by decide
  refine ⟨membership.membersDecode_putRemoved _ _ _
    (membership.membersDecode_delMember _ _ h.decode), ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [apply.bkPut, apply.bkDel, GMap.lookup_insert_ne _ _ (Ne.symm hne),
      GMap.lookup_insert, Option.getD_some]
    by_cases e : id = i
    · subst i; rw [GMap.lookup_delete, GMap.lookup_delete]; rfl
    · rw [GMap.lookup_delete_ne _ (mt (apply.memberKey_inj id i) e), GMap.lookup_delete_ne _ e, h.stored]
  · intro i m hm
    change r.mem.delete id !! i = some m at hm
    by_cases e : id = i
    · subst i; rw [GMap.lookup_delete] at hm; contradiction
    · rw [GMap.lookup_delete_ne _ e] at hm
      exact h.valid i m hm
  · intro k
    simp only [apply.bkPut, apply.bkDel, GMap.lookup_insert, Option.getD_some,
      GMap.lookup_insert_ne _ _ hne]
    by_cases e : apply.memberKey id = k
    · subst k; simp
    · rw [GMap.lookup_insert_ne _ _ e, h.tombstones]
      simp [Ne.symm e]
  · intro i hi
    by_cases e : id = i
    · subst i; exact GMap.lookup_delete _ _
    · exact (GMap.lookup_delete_ne r.mem e).trans
        (h.disjoint i ((List.mem_cons.mp hi).resolve_left (Ne.symm e)))

/-- Successful V3 removal in the existing log-application model. -/
theorem ccRemove (h : MemberImage r removed) (cc : ConfChangeM)
    (ht : cc.type = W32 1) (hv : membership.ccValidOn r.bk cc = true) :
    MemberImage (ccRest true cc r) (cc.nodeId :: removed) := by
  unfold ccRest
  rw [ite_eq_left ⟨rfl, hv⟩, ite_eq_right (show cc.type ≠ W32 0 by
    rw [ht]; exact (by decide : (W32 1 : w32) ≠ W32 0)), ite_eq_left ht]
  exact h.erase cc.nodeId

theorem ccRest_removed (h : MemberImage r removed) (cc : ConfChangeM)
    (hr : cc.nodeId ∈ removed) (v3 : Bool) : ccRest v3 cc r = r := by
  simp [ccRest, h.reject_removed cc hr]

/-- Publishing name and client URLs can change the stored encoding. This
    lemma relates a V3 write to the corresponding in-memory update. -/
theorem publish (h : MemberImage r removed) (a : apply.MemberAttrModel)
    (hn : utf8Valid a.name) (hc : ∀ u ∈ a.clientURLs, utf8Valid u) :
    MemberImage (apply.restUpdateAttrs true a r) removed := by
  unfold apply.restUpdateAttrs
  cases hm : r.mem.lookup a.memberID with
  | none => exact h
  | some m =>
    obtain ⟨hi, hu, hp⟩ := h.valid a.memberID m hm
    have hf : m.id ∉ removed := by
      rw [hi]
      intro hx
      have he := h.disjoint _ hx
      rw [hm] at he; contradiction
    have hs := h.save (m.withAttrs a) ⟨hn, hu.2.1, hc⟩ hp hf
    rw [show (m.withAttrs a).id = a.memberID from hi] at hs
    exact hs

theorem unchanged {s : apply.RestM} (h : MemberImage r removed) (hm : s.mem = r.mem)
    (hl : s.bk.lookup go!"members" = r.bk.lookup go!"members")
    (hr : s.bk.lookup go!"members_removed" = r.bk.lookup go!"members_removed") :
    MemberImage s removed := by
  constructor
  · unfold membership.membersDecode
    rw [hl, hr]; exact h.decode
  · rw [hl, hm]; exact h.stored
  · rw [hm]; exact h.valid
  · rw [hr]; exact h.tombstones
  · rw [hm]; exact h.disjoint

/-- Normal committed entries above the recovered consistent index preserve
    the relation, including when the entry publishes member attributes. -/
theorem normal [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (h : MemberImage r removed) (c0 : w64) (e : EntryModel)
    (ht : e.typ = W32 0) (habove : uint.Z c0 < uint.Z e.index) :
    MemberImage (restEntry c0 e r) removed := by
  unfold restEntry
  rw [ite_eq_left ht, decide_eq_true habove]
  split
  · exact h
  cases hq : apply.irrDecode e.data with
  | none => exact h
  | some rq =>
    dsimp only
    unfold apply.restAfter
    cases rq.clusterVersionSet with
    | some v =>
      refine h.unchanged rfl ?_ ?_
      · exact GMap.lookup_insert_ne _ _ (show go!"cluster" ≠ go!"members" by decide)
      · exact GMap.lookup_insert_ne _ _ (show go!"cluster" ≠ go!"members_removed" by decide)
    | none =>
      dsimp only
      cases ha : rq.clusterMemberAttrSet with
      | some a =>
        have hu := attr_utf8 hq ha
        exact h.publish a hu.1 hu.2
      | none =>
        exact h.unchanged (apply.restAlarmOf_mem rq true r)
          (apply.restAlarmOf_lookup_ne rq true r go!"members" (by decide))
          (apply.restAlarmOf_lookup_ne rq true r go!"members_removed" (by decide))

/-- A committed removal followed by any number of normal entries above
    the recovered index. Both the live map and the removed marker survive
    to the end of the suffix. -/
theorem remove_then_normal [GooseSemantics] [GooseInterp] [GoGlobalContext]
    (h : MemberImage r removed) (c0 : w64) (e : EntryModel) (cc : ConfChangeM)
    (tail : List EntryModel) (he : e.typ = W32 1) (hi : uint.Z c0 < uint.Z e.index)
    (hd : ccDecodeV1 e.data = some cc) (ht : cc.type = W32 1)
    (hv : membership.ccValidOn r.bk cc = true)
    (hn : ∀ a ∈ tail, a.typ = W32 0 ∧ uint.Z c0 < uint.Z a.index) :
    MemberImage ((e :: tail).foldl (fun s a => restEntry c0 a s) r) (cc.nodeId :: removed) := by
  have step : restEntry c0 e r = ccRest true cc r := by
    unfold restEntry
    rw [ite_eq_right (show e.typ ≠ W32 0 by rw [he]; decide), hd, decide_eq_true hi]
  rw [List.foldl_cons, step]
  suffices ∀ s, MemberImage s (cc.nodeId :: removed) →
      MemberImage (tail.foldl (fun t a => restEntry c0 a t) s) (cc.nodeId :: removed) from
    this _ (h.ccRemove cc ht hv)
  induction tail with
  | nil => exact fun _ hs => hs
  | cons a rest ih =>
    intro s hs
    obtain ⟨ha, hia⟩ := hn _ (List.mem_cons_self ..)
    exact ih (fun b hb => hn b (List.mem_cons_of_mem _ hb)) _ (hs.normal c0 a ha hia)

end MemberImage
end Perennial.EtcdGrove.etcd_dist.MembershipWriter
end
