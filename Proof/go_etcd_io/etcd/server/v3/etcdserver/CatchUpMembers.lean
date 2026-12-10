/- Lean-first (no Rocq counterpart).

# Catch-up's case (B) member fact from the restart contract's premises (4(b) Q5, coordinator-E #84 7594968835)

`catchUpKit`'s case (B) (`CatchUpDefs.lean`; ledger 2026-12-10, Round 8, E #84 7594239544) asks for
`(membersOfBk bk).1 ≠ ∅` of the backend's membership buckets `bk` (an empty member set makes the snapshot record's
present-empty `ConfState` differ from `walSrvMr`'s canonical encoding). `membersOfBk_ne_of_restModel` gives it from
the restart contract's existing pure premises (`bootRestartS.kept`): the image `imageRestAt γk γ.boot i L D` (with
`γk.c0 = 0`), the static-membership conjunct (`restModel`'s members' peer URLs are `memBoot`'s), the rest model's
buckets an image of its members (`clusterImageOk`, F12), and a non-empty boot log of the peers (`γ.vs ≠ []`,
`srvBootLogOk`). Go: the backend's `members` bucket holds every member the cluster has (`membership.go:97-117` reads
it back), and a bootstrapped cluster has its boot members. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A key present before `memBoot`'s fold stays present. -/
theorem memBoot_foldl_isSome (l : List EntryM) (mem : GMap w64 apply.MemberM) (k : w64)
    (h : (mem.lookup k).isSome) :
    ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
      | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
      | none => mem) mem).lookup k).isSome := by
  induction l generalizing mem with
  | nil => exact h
  | cons e l ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · next cc _ =>
      by_cases hk : cc.nodeId = k
      · subst hk; rw [GMap.lookup_insert]; rfl
      · rw [GMap.lookup_insert_ne _ _ hk]; exact h
    · exact h

/-- **A non-empty boot log of the peers has a member** (its first entry's `AddNode`). -/
theorem memBoot_ne (vs : List w64) (boot : List EntryM) (hvs : vs ≠ []) (hbl : srvBootLogOk vs boot) :
    ∃ f, ((memBoot boot).lookup f).isSome := by
  obtain ⟨hlen, -, hk⟩ := hbl
  cases boot with
  | nil => cases vs with
    | nil => exact absurd rfl hvs
    | cons _ _ => simp at hlen
  | cons e rest =>
    obtain ⟨-, -, -, m, hdec, -, -⟩ := hk 0 e rfl
    refine ⟨m.nodeId, ?_⟩
    unfold memBoot
    rw [List.foldl_cons]
    apply memBoot_foldl_isSome
    simp only [hdec]
    rw [GMap.lookup_insert]; rfl

/-- **(Q5) The backend's members are not empty** at the restart contract's image (see the file header): a boot member
`f` is a member of the rest model (static membership), so the rest model's `members` bucket holds its record
(`clusterImageOk`), which the image's data and the tracked buckets `bk` hold too (`imageRestAt`, the leases leaving the
bucket), and the read decodes it (`membersOf_decode_holds`). -/
theorem membersOfBk_ne_of_restModel (γk : KVNames) (boot : List EntryM) (vs : List w64) (i : w64)
    (L : List EntryModel) (D : backend.Data) (bk : GMap GoString backend.BktData)
    (hc0 : γk.c0 = W64 0) (hI : imageRestAt γk boot i L D)
    (hbk : ∀ n, membership.memberBkts n → bk.lookup n = D.lookup n)
    (hst : ∀ f, ((restModel (W64 0) boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot boot).lookup f).map apply.MemberM.peerURLs)
    (hci : membership.clusterImageOk (restModel (W64 0) boot L).bk (restModel (W64 0) boot L).mem)
    (hvs : vs ≠ []) (hbl : srvBootLogOk vs boot) :
    (membership.membersOfBk bk).1 ≠ ∅ := by
  obtain ⟨f, hf⟩ := memBoot_ne vs boot hvs hbl
  -- `f` is a member of the rest model
  obtain ⟨mm, hmm⟩ : ∃ mm, (restModel (W64 0) boot L).mem.lookup f = some mm := by
    have := hst f
    cases h : (restModel (W64 0) boot L).mem.lookup f with
    | none =>
      rw [h] at this
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
      rw [hx] at this; simp at this
    | some mm => exact ⟨mm, rfl⟩
  obtain ⟨-, hrec, -⟩ := hci.1 f mm hmm
  -- the tracked buckets' `members` bucket is the rest model's
  obtain ⟨g, -, hg⟩ := imageRestAt_rest hI
  have hD : D.lookup go!"members" = (restModel (W64 0) boot L).bk.lookup go!"members" := by
    rw [hg _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide),
      restLeasesWith_lookup_other _ _ _ _ (by decide), hc0]
  have hbm : ((bk.lookup go!"members").getD ∅).lookup (apply.memberKey f) = some (apply.memberEnc mm) := by
    rw [hbk _ (Or.inl rfl), hD]; exact hrec
  -- the read decodes it
  obtain ⟨hm, hr⟩ := membersDecode_of_image γk boot i L D bk hI hbk
  obtain ⟨ms, hms, hndms⟩ := bootR_members_list _ hm
  obtain ⟨rs, hrs⟩ := bootR_removed_list _ hr
  obtain ⟨h1, -⟩ := membership.membersOf_decode_holds (bk.lookup go!"members")
    (bk.lookup go!"members_removed") ms rs hms hndms hrs
  obtain ⟨mm', hmm', hk, -⟩ := (hms _ _).1 hbm
  have hid : f = mm'.id := apply.memberKey_inj _ _ hk
  have hfind : (ms.find? (fun x => decide (x.id = f))).isSome := by
    rw [List.find?_isSome]; exact ⟨mm', hmm', by simp [hid]⟩
  intro hE
  have h2 := h1 f
  have he : (membership.membersOf (bk.lookup go!"members") (bk.lookup go!"members_removed")).1 !! f = none := by
    show (membership.membersOfBk bk).1 !! f = none
    rw [hE]; rfl
  rw [he] at h2
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hfind
  rw [hx] at h2; simp at h2

/-- A key of `memBoot`'s fold is one it started with or the node of a decoded entry. -/
theorem memBoot_foldl_mem (l : List EntryM) (mem : GMap w64 apply.MemberM) (k : w64)
    (h : ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
      | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
      | none => mem) mem).lookup k).isSome) :
    (mem.lookup k).isSome ∨ k ∈ l.filterMap (fun e => (ccDecodeV1 e.Data').map (·.nodeId)) := by
  induction l generalizing mem with
  | nil => exact Or.inl h
  | cons e l ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h1 | h1
    · cases hd : ccDecodeV1 e.Data' with
      | none => simp only [hd] at h1; exact Or.inl h1
      | some cc =>
        simp only [hd] at h1
        by_cases hk : cc.nodeId = k
        · right; simp [hd, hk]
        · rw [GMap.lookup_insert_ne _ _ hk] at h1; exact Or.inl h1
    · right
      cases hd : ccDecodeV1 e.Data' <;> simp [hd, h1]

/-- **(4(b) P13-2, E #84 7602561451, condition (a)) The backend's members are fewer than `2^32`** at the restart
contract's image: a key of `D`'s `members` bucket is a rest-model member's (`clusterImageOk`'s "nothing else", through
`imageRestAt`'s buckets), so a boot member (static membership), so the node of a boot entry; a duplicate-free list of
such ids is no longer than the boot log, which `.kept`'s `γ.cl.bootLen < 2 ^ 32` bounds. What case (B)'s snapshot
record bound (`walSnapCanon_enc_len`) needs of the members' keys. -/
theorem membersKeys_lt_of_restModel (γk : KVNames) (boot : List EntryM) (i : w64) (L : List EntryModel)
    (D : backend.Data) (hc0 : γk.c0 = W64 0) (hI : imageRestAt γk boot i L D)
    (hst : ∀ f, ((restModel (W64 0) boot L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot boot).lookup f).map apply.MemberM.peerURLs)
    (hci : membership.clusterImageOk (restModel (W64 0) boot L).bk (restModel (W64 0) boot L).mem)
    (hlen : boot.length < 2 ^ 32) (keys : List w64) (hnd : keys.Nodup)
    (hk : ∀ k ∈ keys, (((D.lookup go!"members").getD ∅).lookup (apply.memberKey k)).isSome) :
    keys.length < 2 ^ 32 := by
  obtain ⟨g, -, hg⟩ := imageRestAt_rest hI
  have hD : D.lookup go!"members" = (restModel (W64 0) boot L).bk.lookup go!"members" := by
    rw [hg _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide),
      restLeasesWith_lookup_other _ _ _ _ (by decide), hc0]
  have hsub : keys ⊆ boot.filterMap (fun e => (ccDecodeV1 e.Data').map (·.nodeId)) := by
    intro k hkk
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hk k hkk)
    rw [hD] at hv
    obtain ⟨id, hid, hms⟩ := hci.2.1 _ _ hv
    have hkid := apply.memberKey_inj _ _ hid
    subst hkid
    have hb : ((memBoot boot).lookup k).isSome := by
      have := hst k
      obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 hms
      have hmm' : (restModel (W64 0) boot L).mem.lookup k = some mm := hmm
      rw [hmm'] at this
      cases hb : (memBoot boot).lookup k with
      | none => rw [hb] at this; simp at this
      | some _ => rfl
    unfold memBoot at hb
    rcases memBoot_foldl_mem boot ∅ k hb with h0 | h0
    · simp at h0
    · exact h0
  have h1 := (List.subperm_of_subset hnd hsub).length_le
  have h2 : (boot.filterMap (fun e => (ccDecodeV1 e.Data').map (·.nodeId))).length ≤ boot.length :=
    List.length_filterMap_le _ _
  omega

end pure

end EtcdGrove
end Perennial
