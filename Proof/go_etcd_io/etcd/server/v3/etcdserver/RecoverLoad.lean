module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonMemberRT
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ClusterVersionLoad

/-! # What `RaftCluster.Recover` loads from an image (recover-proof, 2026-12-04)

The facts `RaftCluster.Recover.wp_proof` needs of the members it reads back from an image `r` of the members `mem'`
(`membership.clusterImageOk r mem'`): the members read's premise (`membersDecode`), its removed map empty, and its
records whole members of `mem'` (`membersReadT_memAt`: each record the image's member, by the round trip
`memDecodeT_encB`/`encSt_m`, its peer-URL slice nil exactly when the member says so, from `memBucketsOk`'s
`peerNil = true → peerURLs = []` and `memDecPostT`'s two directions). -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

/-- Two maps with the same keys have the same size. -/
theorem gmap_size_of_isSome {V W : Type} (a : GMap w64 V) (b : GMap w64 W)
    (h : ∀ k, (a !! k).isSome = (b !! k).isSome) : GMap.size a = GMap.size b := by
  rw [← GMap.size_dom a, ← GMap.size_dom b]
  congr 1
  apply GMap.map_eq
  intro k
  simp only [GMap.lookup_domSet]
  have hk := h k
  cases ha : a !! k <;> cases hb : b !! k <;> simp_all

section pure
variable [GooseExts]

/-- An image's `members` keys are its members' (`memBucketsOk`'s first two clauses). -/
theorem membership.clusterImageOk_key (r : GMap GoString backend.BktData) (mem' : GMap w64 apply.MemberM)
    (h : membership.clusterImageOk r mem') (id : w64) :
    (((r.lookup go!"members").getD ∅).lookup (apply.memberKey id)).isSome = (mem' !! id).isSome := by
  obtain ⟨h1, h2, -⟩ := h
  cases e : mem' !! id with
  | some mm => rw [(h1 id mm e).2.1]; rfl
  | none =>
    cases e2 : ((r.lookup go!"members").getD ∅).lookup (apply.memberKey id) with
    | none => rfl
    | some v =>
      obtain ⟨id', hk, hs⟩ := h2 _ v e2
      have hid := apply.memberKey_inj _ _ hk
      subst hid
      rw [e] at hs; cases hs

/-- **The members read's premise holds of an image.** -/
theorem membership.clusterImageOk_membersDecode (r : GMap GoString backend.BktData)
    (mem' : GMap w64 apply.MemberM) (h : membership.clusterImageOk r mem') :
    membership.membersDecode r := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨fun k v hv => ?_, fun k v hv => ?_⟩
  · obtain ⟨id, rfl, hs⟩ := h2 k v hv
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hid, hl, -⟩ := h1 id mm hmm
    refine ⟨mm, by rw [hid], ?_⟩
    rw [hl] at hv; cases hv; rfl
  · rw [h3 k] at hv; cases hv

/-- **An image's removed map is empty.** -/
theorem membership.clusterImageOk_removed (r : GMap GoString backend.BktData)
    (mem' : GMap w64 apply.MemberM) (h : membership.clusterImageOk r mem') :
    (membership.membersOfBk r).2 = ∅ := by
  obtain ⟨-, -, h3, -⟩ := h
  apply GMap.map_eq
  intro id
  have := membership.membersOf_decodeRm (r.lookup go!"members") (r.lookup go!"members_removed") []
    (fun k => by rw [h3 k]; simp) id
  show (membership.membersOf _ _).2 !! id = _
  rw [this]; rfl

end pure

section sep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **A record decoded from a member's JSON is that member**, at the whole fraction: its fields and URL lists are
the member's (valid UTF-8, so the round trip gives them back), and its peer-URL slice is nil exactly when the member
says so (the member flagged only with no peer URLs; the decoder's flag both ways). -/
theorem membership.memDecPostT_memberAt (l : Loc) (mm : apply.MemberM) (hu : mm.utf8Ok)
    (hc : mm.peerNil = true → mm.peerURLs = []) :
    membership.memDecPostT (GF := GF) l (membership.encSt mm.peerNil mm) ⊢
      |==> membership.memberAt l 1 mm := by
  have hm := membership.encSt_m mm.peerNil mm hu.1 hu.2.1 hu.2.2
  have hspn : (membership.encSt mm.peerNil mm).peerNil = (mm.peerNil && decide (mm.peerURLs = [])) := rfl
  iintro Hpost
  iunfold membership.memDecPostT at Hpost
  icases Hpost with ⟨%v', Hl, Hpus, Hcus, %Hv⟩
  obtain ⟨hid, hil, hnm, hpn1, -, hpn2⟩ := Hv
  rw [hm] at hid hil hnm
  have hpus : (membership.encSt mm.peerNil mm).m.peerURLs = mm.peerURLs := by rw [hm]
  have hcus : (membership.encSt mm.peerNil mm).m.clientURLs = mm.clientURLs := by rw [hm]
  have hpn : mm.peerNil = true ↔ v'.RaftAttributes'.PeerURLs' = slice.nil := by
    constructor
    · intro h; apply hpn1; rw [hspn, h, hc h]; try rfl
    · intro h
      cases e : mm.peerNil
      · exfalso; exact hpn2 (by rw [hspn, e]; try rfl) h
      · rfl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  iStructNamed Hl
  ihave %Hra := typedPointsto_not_null _ _ _ $$ RaftAttributes
  ihave %Hat := typedPointsto_not_null _ _ _ $$ Attributes
  iStructNamed RaftAttributes
  iStructNamed Attributes
  iapply (membership.memberAt_of_owned l 1 mm v'.RaftAttributes'.PeerURLs' v'.Attributes'.ClientURLs' Hnn hpn Hra Hat)
  rw [← hpus, ← hcus]
  simp only [] at hid hil hnm
  rw [← hid, ← hil, ← hnm]
  iframe

open go_etcd_io.etcd.server.v3.etcdserver.api in
/-- **The members read of an image gives the image's members whole**: the map `mp` holds a record for each of
`mem'`'s keys, each the member at the whole fraction. -/
theorem membership.membersReadT_memAt (mp : Loc) (r : GMap GoString backend.BktData)
    (mem' : GMap w64 apply.MemberM) (h : membership.clusterImageOk r mem') :
    membership.membersReadT (GF := GF) mp r ⊢
      |==> ∃ ml : GMap w64 Loc, mp ↦$ ml ∗ ⌜membership.memDom ml mem'⌝ ∗
        [∗map] k ↦ m ∈ ml, membership.memberAt m 1 ((mem' !! k).getD default) := by
  iintro Hr
  iunfold membership.membersReadT at Hr
  icases Hr with ⟨%ml, Hmp, %Hdom, -, Hb⟩
  have hkeys : ∀ k, (ml !! k).isSome = (mem' !! k).isSome := fun k => by
    rw [Hdom k, membership.clusterImageOk_key r mem' h k]
  have helem : ∀ (k : w64) (l : Loc), ml !! k = some l →
      (∃ (v : GoString) (st : membership.MemSt),
        ⌜((r.lookup go!"members").getD ∅).lookup (apply.memberKey k) = some v ∧
          membership.memDecodeT ⟨k, [], false, [], [], true⟩ v = some st ∧ st.m.id = k⌝ ∗
        membership.memDecPostT (GF := GF) l st) ⊢
      |==> membership.memberAt l 1 ((mem' !! k).getD default) := by
    intro k l hl
    iintro ⟨%v, %st, %Hst, Hpost⟩
    obtain ⟨h1, h2, -⟩ := Hst
    have hs : (mem' !! k).isSome := by rw [← hkeys k, hl]; rfl
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨-, hlk, hu, hc⟩ := h.1 k mm hmm
    rw [hlk] at h1
    cases h1
    rw [show apply.memberEnc mm = membership.memberEncB mm.peerNil mm from rfl,
      membership.memDecodeT_encB] at h2
    cases h2
    rw [hmm, Option.getD_some]
    iapply membership.memDecPostT_memberAt l mm hu hc
    iexact Hpost
  ihave Hb := BigSepM.bigSepM_mono (fun {k l} hl => helem k l hl) $$ Hb
  imod BigSepM.bigSepM_bupd $$ Hb with Hb
  imodintro
  iexists ml
  iframe Hmp Hb
  ipureintro
  exact ⟨hkeys, gmap_size_of_isSome ml mem' hkeys⟩

/-- **The version `UnsafeLoad` loads is nil exactly when the image holds none** (#102 item 11, 2026-12-22). -/
theorem membership.clusterVersion_loaded_iff (r : GMap GoString backend.BktData) (v : Loc) :
    (match (backend.bktOf r go!"cluster").lookup go!"clusterVersion" with
      | none => iprop(⌜v = null⌝)
      | some s => iprop(∃ x : github_com.Masterminds.semver.v3.Version,
          ⌜v ≠ null ∧ semver.parse s = some x⌝ ∗ v ↦□ x) : IProp GF) ⊢
      ⌜v ≠ null ↔ apply.clusterVerIn r⌝ := by
  unfold apply.clusterVerIn apply.clusterVersionKey
  split
  · rename_i hs
    iintro %hv; ipureintro; simp [hs, hv]
  · rename_i s hs
    iintro ⟨%x, %hx, -⟩
    ipureintro; simp [hs, hx.1]

/-- **The version `UnsafeLoad` loads from an image**: nil, or a read-only version that this server's version
accepts (`MustDetectDowngrade`) and whose rendering is `clusterStrOk` (the lock's version slot), from `memBucketsOk`'s
`cluster` clause (`apply.clusterVersion_load`). -/
theorem membership.clusterVersion_loaded (r : GMap GoString backend.BktData) (mem' : GMap w64 apply.MemberM)
    (h : membership.clusterImageOk r mem') (v : Loc) :
    (match (backend.bktOf r go!"cluster").lookup go!"clusterVersion" with
      | none => iprop(⌜v = null⌝)
      | some s => iprop(∃ x : github_com.Masterminds.semver.v3.Version,
          ⌜v ≠ null ∧ semver.parse s = some x⌝ ∗ v ↦□ x) : IProp GF) ⊢
      ⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗
        ⌜v ≠ null ∧ (∀ xs, semver.parse apply.serverVersionStr = some xs → version.svAccepts xs x) ∧
          apply.clusterStrOk (semver.render x)⌝ := by
  obtain ⟨-, -, -, h4, -⟩ := h
  split
  · iintro %hv; ileft; ipureintro; exact hv
  · rename_i s hs
    iintro ⟨%x, %hx, #Hx⟩
    iright
    iexists x
    iframe Hx
    ipureintro
    have hl := (apply.clusterVersion_load (h4 s hs)).2 x hx.2
    exact ⟨hx.1, hl.1, hl.2⟩

end sep

end EtcdGrove
end Perennial
