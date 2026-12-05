/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchRequest__PbModelSize.lean` (#37 S4.3 batch G):
`WatchRequest`'s (`WatchRequest__PbModelSize.lean`, batch E) without the recursion: the oneof's `switch`, joined, each
member's size by its own `PbModelSize`, then the unknown fields and the cache. The owned variant calls the
member's frozen triple.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCancelRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchProgressRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-! ## The running sum's steps -/

/-- A member's record added to an empty sum. -/
theorem watchReqSz_member (k : w64) (S U : Nat) (hk : S < 2 ^ 63 → sint.Z k = S) (hb : msgLen S + U < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = msgLen S := by
  have hS : S < 2 ^ 63 := by have := msgLen_gt S; omega
  have := sizeStep (W64 0) k 0 S rfl (hk hS) (by unfold msgLen at hb; omega)
  rw [this]; unfold msgLen; omega

/-- The unknown fields added. -/
theorem watchReqSz_end (nv L : w64) (A U : Nat) (hL : uint.nat L = U) (hn : sint.Z nv = A) (hb : A + U < 2 ^ 63) :
    sint.Z (nv + L) = A + U := by
  rw [models_lab.pbcodec.w64OfNat L U hL]
  exact sizeAdd nv A U hn hb

set_option goose.wp.extras true

/-! ## Frozen -/

set_option maxHeartbeats 400000000 in
theorem WatchRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_CreateSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CancelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ProgressSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG))
 :
    WatchRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  rcases c with ⟨o, u⟩
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := watchReqRoC_cells l ⟨o, u⟩ $$ Hro
  simp only [watchReqRoC]
  icases Hro with ⟨%Hl, ⟨%iv, #HR, #HO⟩, #Hpb, %Huf⟩
  ihave ⟨Hpf, #Hmf⟩ := watchReqSz_fresh_split l ⟨o, u⟩ iv fr $$ HR Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.WatchRequest l u (watchReqSize ⟨o, u⟩) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  have hS : watchReqSize ⟨o, u⟩ = watchReqUSize o + u.length := rfl
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o', Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.WatchRequest l u γ sc o' (watchReqSize ⟨o, u⟩) fr $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o'; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h.1
  -- the member: the type switch, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜watchReqSize ⟨o, u⟩ < 2 ^ 63 → sint.Z nv1 = watchReqUSize o⌝ ∗
        "Hmo" ∷ (⌜watchReqSize ⟨o, u⟩ < 2 ^ 63⌝ -∗ watchReqUFresh iv o) ∗
        "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv)) at next
      with [n m cached] as ⟨%nv1, n, m, %Hn1, Hmo, cached⟩
    rcases o with _ | (r | r | r)
    · simp only [watchReqURo]
      icases HO with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      isplitr
      · ipureintro; intro _; rfl
      · iintro -; simp only [watchReqUFresh]; itrivial
    · simp only [watchReqURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := watchReqSz_get_create iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_CreateSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : watchReqSize ⟨some (.create r), u⟩ < 2 ^ 63, msgLen (watchCreateReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [watchReqSize, watchReqUSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact watchReqSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold watchReqUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (watchCreateReqFresh q r) (watchCreateReqSize r)
          (by have := hb h; have := msgLen_gt (watchCreateReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [watchReqURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := watchReqSz_get_cancel iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_CancelSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : watchReqSize ⟨some (.cancel r), u⟩ < 2 ^ 63, msgLen (watchCancelReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [watchReqSize, watchReqUSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact watchReqSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold watchReqUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (watchCancelReqFresh q r) (watchCancelReqSize r)
          (by have := hb h; have := msgLen_gt (watchCancelReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [watchReqURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := watchReqSz_get_progress iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_ProgressSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : watchReqSize ⟨some (.progress r), u⟩ < 2 ^ 63,
          msgLen (watchProgressReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [watchReqSize, watchReqUSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact watchReqSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold watchReqUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (watchProgressReqFresh q r) (watchProgressReqSize r)
          (by have := hb h; have := msgLen_gt (watchProgressReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : watchReqSize ⟨o, u⟩ < 2 ^ 63 → sint.Z M = watchReqSize ⟨o, u⟩ := by
      intro hb
      rw [hM, watchReqSz_end nv1 us.len _ _ hul (Hn1 hb) (by rw [hS] at hb; omega), hS]
      push_cast; rfl
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp))
    icases Hi with ⟨%st', %sc', %o'', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.WatchRequest l _ γ sc' o'' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o3, Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o3; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact key
    · iintro %Hc
      first
        | (exfalso; revert Hc; simp; done)
        | (rw [watchReqFresh_eq]
           isplitl [Hrf]
           · unfold pbFresh pbCacheInv
             iexists γ
             iframe Hinv
             iapply Hrf
             ipureintro; exact Hc.2
           iexists iv
           iframe HR
           iapply Hmo; ipureintro; exact Hc.2)

/-- The owned call's freshness premise split: the cache's value and the member's witness. -/
theorem watchReqSz_ownPre_split (sc : w32) (iv : GoInterface) (c : WatchReqC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (watchReqSize c)⌝ ∗ watchReqUFresh (GF := GF) iv c.req else True) ⊢
      ⌜cached = true → sc = cacheStore (watchReqSize c)⌝ ∗ (if cached then watchReqUFresh iv c.req else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem WatchRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_CreateSize : WatchCreateRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_CancelSize : WatchCancelRequest.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_ProgressSize : WatchProgressRequest.PbModelSize.spec (GF := GF) (hG := hG))
    :
    WatchRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc iv cached
  rcases c with ⟨o, u⟩
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hmf0⟩ := watchReqSz_ownPre_split sc iv ⟨o, u⟩ cached $$ Hpre
  obtain ⟨fr, hfr⟩ : ∃ fr : Bool, fr = cached := ⟨cached, rfl⟩
  have hcf : cached = true → fr = true := fun h => hfr ▸ h
  ihave #Hmf : (if fr = true then watchReqUFresh iv o else True) $$ []
  · rw [hfr]; iexact Hmf0
  iclear Hmf0
  iunfold watchReqOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #HO, ⟨%du, HUs⟩⟩
  obtain ⟨hiv, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  have hul : uint.nat sv.unknownFields'.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  have hS : watchReqSize ⟨o, u⟩ = watchReqUSize o + u.length := rfl
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, RQ, us, S⟩
  simp only at hiv hsc hul ⊢
  subst RQ S
  iStructNamed Hl
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl0]; wp_auto)
  rotate_left
  -- cached: the size cache (the size: the caller's premise)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists sc
  iframe sizeCache
  iintro sizeCache
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  · have hsc := Hsc0 rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold watchReqOwnP
      iexists (etcdserverpb.WatchRequest.mk st iv us _)
      isplitl [state RequestUnion unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe HO
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      refine ⟨?_, hsc⟩
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %_
      subst hfr
      simp only [↓reduceIte]
      iexact Hmf
  -- the member: the type switch, joined
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hn1" ∷ ⌜watchReqSize ⟨o, u⟩ < 2 ^ 63 → sint.Z nv1 = watchReqUSize o⌝ ∗
        "Hmo" ∷ (⌜watchReqSize ⟨o, u⟩ < 2 ^ 63⌝ -∗ watchReqUFresh iv o) ∗
        "cached" ∷ (∃ cv : Bool, cached_ptr ↦ cv) ∗
        "RequestUnion" ∷ l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦ iv) at next
      with [n m cached RequestUnion] as ⟨%nv1, n, m, %Hn1, Hmo, cached, RequestUnion⟩
    rcases o with _ | (r | r | r)
    · simp only [watchReqURo]
      icases HO with %hiv
      subst hiv
      wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      isplitr
      · ipureintro; intro _; rfl
      · iintro -; simp only [watchReqUFresh]; itrivial
    · simp only [watchReqURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := watchReqSz_get_create iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_CreateSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : watchReqSize ⟨some (.create r), u⟩ < 2 ^ 63, msgLen (watchCreateReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [watchReqSize, watchReqUSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact watchReqSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold watchReqUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (watchCreateReqFresh q r) (watchCreateReqSize r)
          (by have := hb h; have := msgLen_gt (watchCreateReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [watchReqURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := watchReqSz_get_cancel iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_CancelSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : watchReqSize ⟨some (.cancel r), u⟩ < 2 ^ 63, msgLen (watchCancelReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [watchReqSize, watchReqUSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact watchReqSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold watchReqUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (watchCancelReqFresh q r) (watchCancelReqSize r)
          (by have := hb h; have := msgLen_gt (watchCancelReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
    · simp only [watchReqURo]
      icases HO with ⟨%w, %q, %hiv, #HW, #HQ⟩
      rcases hiv with ⟨hiv, hw⟩
      ihave #Hqf := watchReqSz_get_progress iv r w q hiv fr $$ HW Hmf
      subst hiv
      wp_auto
      simp only [decide_eq_false hw]
      wp_auto
      wp_apply (wp_ProgressSize q r _ fr) $$ [$Hpkg $HQ $Hqf] as %k ⟨%Hk, Hkf⟩
      wp_apply wp_SizeVarint
      try wp_auto
      first | wp_join_done | skip
      ihave cached : (∃ cv : Bool, cached_ptr ↦ cv) $$ [cached]
      · iexists _; iexact cached
      iexists _
      iframe
      have hb : ∀ hb : watchReqSize ⟨some (.progress r), u⟩ < 2 ^ 63,
          msgLen (watchProgressReqSize r) + u.length < 2 ^ 63 :=
        fun hb => by simp only [watchReqSize, watchReqUSize] at hb; omega
      isplitr
      · ipureintro
        intro h
        exact watchReqSz_member k _ u.length (fun h' => Hk (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) h')
          (hb h)
      · iintro %h
        iunfold watchReqUFresh
        iexists w, q
        iframe HW
        isplitr
        · ipureintro; rfl
        iapply (reqOpSz_fresh_of fr _ hcf (watchProgressReqFresh q r) (watchProgressReqSize r)
          (by have := hb h; have := msgLen_gt (watchProgressReqSize r); omega))
        isplitr [Hkf]
        · iexact Hqf
        · iintro %h0
          first
            | exact absurd h0.1 (by decide)
            | (iapply Hkf; ipureintro; exact h0.2)
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : watchReqSize ⟨o, u⟩ < 2 ^ 63 → sint.Z M = watchReqSize ⟨o, u⟩ := by
      intro hb
      rw [hM, watchReqSz_end nv1 us.len _ _ hul (Hn1 hb) (by rw [hS] at hb; omega), hS]
      push_cast; rfl
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
    iintro Hclose
    inext
    iexists _
    iframe sizeCache
    iintro sizeCache
    imod Hclose with -
    imodintro
    wp_auto
    iapply HΦ
    iexists _
    isplitl [state RequestUnion unknownFields sizeCache HUs]
    · unfold watchReqOwnP
      iexists (etcdserverpb.WatchRequest.mk st iv us _)
      isplitl [state RequestUnion unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe HO
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · iexact Hmo

end proof

end EtcdGrove
end Perennial
