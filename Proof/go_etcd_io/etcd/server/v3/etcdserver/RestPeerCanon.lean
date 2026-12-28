module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest

/-! # The model's members set the peer-URL nil flag only on an empty list (recover-proof, 2026-12-04)

`membership.memBucketsOk`'s members clause asks of each member `mm.peerNil = true → mm.peerURLs = []`
(`peerCanon`; ledger 2026-12-04, "`memBucketsOk`: the members' peer-URL nil flag canonical"): `memberEnc` reads the
flag only on an empty list, and `memberAt` ties it to a nil slice. What claims `clusterImageOk` of `restModel`'s
members (the axiom `clusterImageOk_restModel.wp_proof`, the hypothesis `bootClusterImageR.spec`) claims it of them;
this file proves that part: every member `restModel` keeps has it (`restModel_peerCanon`). The boot's members and
`ccRest`'s are `ccMemberAt cc`, the decoded context's member (`ccMemberOf`), which starts at `ccZero`'s (`true`,
`[]`) and whose `peerURLs` case sets `peerNil := v.isNull` with `strsOf .null = some []`; `restUpdateAttrs`'s
`withAttrs` changes only the name and client URLs. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3

/-- **The member's peer-URL nil flag is set only on an empty list.** -/
def apply.MemberM.peerCanon (mm : apply.MemberM) : Prop := mm.peerNil = true → mm.peerURLs = []

/-- **Every member of `mem` has `peerCanon`.** -/
def memPeerCanon (mem : GMap w64 apply.MemberM) : Prop :=
  ∀ id m, mem.lookup id = some m → m.peerCanon

theorem memPeerCanon_empty : memPeerCanon ∅ := by
  intro id m h; simp at h

theorem memPeerCanon_insert (mem : GMap w64 apply.MemberM) (id : w64) (m : apply.MemberM)
    (h : memPeerCanon mem) (hm : m.peerCanon) : memPeerCanon (mem.insert id m) := by
  intro id' m' hl
  rw [GMap.lookup_insert_eq_iff] at hl
  by_cases e : id = id'
  · rw [if_pos e] at hl; cases hl; exact hm
  · rw [if_neg e] at hl; exact h id' m' hl

theorem memPeerCanon_delete (mem : GMap w64 apply.MemberM) (id : w64) (h : memPeerCanon mem) :
    memPeerCanon (mem.delete id) := by
  intro id' m' hl
  rw [GMap.lookup_delete_iff] at hl
  by_cases e : id = id'
  · rw [if_pos e] at hl; cases hl
  · rw [if_neg e] at hl; exact h id' m' hl

/-- One decoded member keeps `peerCanon`. -/
theorem membership.ccSet_peerCanon (k : List w8) (v : membership.JVal) (r r' : membership.CcM)
    (h : r.m.peerCanon) (hs : membership.ccSet k v r = some r') : r'.m.peerCanon := by
  unfold membership.ccSet at hs
  split at hs
  · split at hs
    · split at hs
      · cases hs; exact h
      · cases hs
    · cases hs
  split at hs
  · cases v with
    | null =>
      simp only [membership.strsOf, Option.map_some] at hs
      cases hs; intro _; rfl
    | arr xs =>
      simp only [membership.strsOf] at hs
      split at hs
      · simp only [Option.map_some] at hs
        cases hs; intro hn; simp [membership.JVal.isNull] at hn
      · cases hs
    | _ => simp [membership.strsOf] at hs
  split at hs
  · split at hs
    · cases hs; exact h
    · cases hs
  split at hs
  · split at hs
    · split at hs
      · cases hs; exact h
      · cases hs
    · cases hs
  split at hs
  · cases e : membership.strsOf v with
    | none => rw [e] at hs; cases hs
    | some xs => rw [e] at hs; cases hs; exact h
  split at hs
  · split at hs
    · cases hs; exact h
    · cases hs
  · cases hs

/-- The members decoded in order keep `peerCanon`. -/
theorem membership.ccFold_peerCanon (ms : List (List w8 × membership.JVal)) (r r' : membership.CcM)
    (h : r.m.peerCanon) (hf : membership.ccFold ms r = some r') : r'.m.peerCanon := by
  induction ms generalizing r with
  | nil => cases hf; exact h
  | cons kv ms ih =>
    obtain ⟨k, v⟩ := kv
    simp only [membership.ccFold] at hf
    cases e : membership.ccSet k v r with
    | none => rw [e] at hf; cases hf
    | some r1 =>
      rw [e] at hf
      exact ih r1 (membership.ccSet_peerCanon k v r r1 h e) hf

/-- **A conf change's context member has `peerCanon`** (the zero member when it does not decode). -/
theorem membership.ccMemberOf_peerCanon (bs : List w8) : (membership.ccMemberOf bs).peerCanon := by
  unfold membership.ccMemberOf
  cases e : membership.ccDecode bs with
  | none => intro _; rfl
  | some r =>
    unfold membership.ccDecode at e
    split at e
    · exact membership.ccFold_peerCanon _ _ _ (fun _ => rfl) e
    · cases e

theorem membership.ccMemberAt_peerCanon [GooseExts] (m : ConfChangeM) :
    (membership.ccMemberAt m).peerCanon :=
  membership.ccMemberOf_peerCanon m.context

theorem restAfter_peerCanon [GooseExts] (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM)
    (h : memPeerCanon r.mem) : memPeerCanon (apply.restAfter rq v3 r).mem := by
  unfold apply.restAfter
  split
  · unfold apply.restSetVersion
    cases v3 <;> simpa [apply.RestM.putIn_mem] using h
  · split
    next a ha =>
      unfold apply.restUpdateAttrs
      split
      · exact h
      next m hl =>
        have hi : memPeerCanon (r.mem.insert a.memberID (m.withAttrs a)) :=
          memPeerCanon_insert _ _ _ h (h _ m hl)
        cases v3 <;> simpa [apply.RestM.putIn_mem] using hi
    next => first
      | simpa [apply.restAlarmOf_mem] using h
      | simpa [apply.restAlarmOf_mem, apply.restAlarmOf_lookup_ne _ _ _ go!"members" (by decide),
          apply.restAlarmOf_lookup_ne _ _ _ go!"members_removed" (by decide),
          apply.restAlarmOf_lookup_ne _ _ _ go!"cluster" (by decide)] using h

theorem ccRest_peerCanon [GooseExts] (v3 : Bool) (m : ConfChangeM) (r : apply.RestM)
    (h : memPeerCanon r.mem) : memPeerCanon (ccRest v3 m r).mem := by
  unfold ccRest
  split
  · split
    · rw [apply.RestM.putIn_mem]
      apply memPeerCanon_insert _ _ _ h
      unfold membership.ccSaved
      cases hp : membership.ccIsPromote m.context
      · exact membership.ccMemberAt_peerCanon m
      · cases hm : r.mem !! m.nodeId with
        | none => exact membership.ccMemberAt_peerCanon m
        | some x => exact h m.nodeId x hm
    · split
      · rw [apply.RestM.putIn_mem, apply.RestM.delIn_mem]
        exact memPeerCanon_delete _ _ h
      · exact h
  · exact h

theorem restEntry_peerCanon [GooseExts] (c0 : w64) (e : EntryModel) (r : apply.RestM)
    (h : memPeerCanon r.mem) : memPeerCanon (restEntry c0 e r).mem := by
  unfold restEntry
  split
  · split
    · exact h
    · split
      · exact restAfter_peerCanon _ _ _ h
      · exact h
  · split
    · exact ccRest_peerCanon _ _ _ h
    · exact h

/-- **The boot's members have `peerCanon`** (each `ccMemberAt cc`). -/
theorem memBoot_peerCanon [GooseExts] (bootLog : List EntryM) : memPeerCanon (memBoot bootLog) := by
  unfold memBoot
  suffices H : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM), memPeerCanon acc →
      memPeerCanon (l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc) from H bootLog ∅ memPeerCanon_empty
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e l ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    split
    · exact memPeerCanon_insert _ _ _ h (membership.ccMemberAt_peerCanon _)
    · exact h

theorem foldl_restEntry_peerCanon [GooseExts] (c0 : w64) (L : List EntryModel) :
    ∀ (r : apply.RestM), memPeerCanon r.mem →
      memPeerCanon (L.foldl (fun r m => restEntry c0 m r) r).mem := by
  induction L with
  | nil => intro r hr; exact hr
  | cons e L ih => intro r hr; exact ih _ (restEntry_peerCanon c0 e r hr)

/-- **Every member `restModel` keeps sets its peer-URL nil flag only on an empty list**: the part of
`clusterImageOk (restModel c0 bootLog L).bk (restModel c0 bootLog L).mem` that `memBucketsOk`'s members clause
gained on 2026-12-04 (`peerNil = true → peerURLs = []`) is a theorem, so the axiom
`clusterImageOk_restModel.wp_proof` claims nothing more by it. -/
theorem restModel_peerCanon [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) :
    ∀ id mm, (restModel c0 bootLog L).mem !! id = some mm → mm.peerNil = true → mm.peerURLs = [] :=
  foldl_restEntry_peerCanon c0 L (restBoot bootLog) (memBoot_peerCanon bootLog)

end EtcdGrove
end Perennial
