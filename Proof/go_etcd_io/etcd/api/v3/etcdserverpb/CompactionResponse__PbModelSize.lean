/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/CompactionResponse__PbModelSize.lean`: as `PutRequest`'s
(`PutRequest__PbModelSize.lean`), each present sub-message's size by its own `PbModelSize(cached)` (under
its witness, the parent's, when cached), the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32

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
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance compactResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem compactRespFresh_split (l : Loc) (c : CompactRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.CompactionResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      (if fr then compactRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.CompactionResponse l c.uf (compactRespSize c) else True) ∗
      (if fr then compactRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold compactRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem compactRespSubFresh_hdr (ph : Loc) (h : HdrC) (u : List w8) (fr : Bool) :
    (if fr then compactRespSubFresh (GF := GF) ph ⟨some h, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold compactRespSubFresh; iintro H; iexact H

theorem compactRespSubFresh_hdr' (ph : Loc) (h : HdrC) (u : List w8) :
    compactRespSubFresh (GF := GF) ph ⟨some h, u⟩ ⊢ hdrFresh ph h := by
  unfold compactRespSubFresh; iintro H; iexact H

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem CompactionResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    CompactionResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := compactRespRoC_cells l c $$ Hro
  iunfold compactRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold compactRespSubs at Hsubs
  icases Hsubs with ⟨%ph, #HH, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := compactRespFresh_split l c ph fr $$ HH Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.CompactionResponse l c.uf (compactRespSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.CompactionResponse l c.uf γ sc o (compactRespSize c) fr $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o; iframe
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
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, u⟩
  all_goals simp only [optHdr] at Huf Hul ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := compactRespSubFresh_hdr ph _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `compactRespSize`, from the sub-messages' sizes, when it fits an `int`
    have key : compactRespSize rc < 2 ^ 63 → sint.Z M = compactRespSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      simp only [compactRespSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = hdrSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (hdrSize h) = A at hsz ⊢
      try generalize hdrSize h = SH at hsz ⊢
      try rw [show (0 : w64) = W64 0 from rfl]
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    subst hrc
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.CompactionResponse l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact key
    · iintro %Hc
      all_goals (try (exfalso; revert Hc; simp; done))
      all_goals
        unfold compactRespFresh
        isplitl [Hrf]
        · unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2
        iexists _
        iframe HH
        unfold compactRespSubFresh
        simp only
        first
          | (iapply Hhfr
             ipureintro
             have := Hc.2
             simp only [compactRespSize, optLenSize, Option.map] at this
             first | exact ⟨Hc.1, by omega⟩ | omega)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem compactRespOwnPre_split (sc : w32) (ph : Loc) (c : CompactRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (compactRespSize c)⌝ ∗ compactRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → sc = cacheStore (compactRespSize c)⌝ ∗
        (if cached then compactRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem CompactionResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG)) :
    CompactionResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := compactRespOwnPre_split sc ph c cached $$ Hpre
  iunfold compactRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, us, S⟩
  simp only at hph hsc Hul ⊢
  subst PH S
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
    · unfold compactRespOwnP
      iexists (etcdserverpb.CompactionResponse.mk st ph us _)
      isplitl [state Header unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hh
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
    · iintro %_; iexact Hsf
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, u⟩
  all_goals simp only [optHdr] at Huf Hul ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | (wp_apply (wp_HdrSize ph h false false) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_HdrSize ph h true true) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [↓reduceIte]; iapply compactRespSubFresh_hdr'; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : compactRespSize rc < 2 ^ 63 → sint.Z M = compactRespSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      simp only [compactRespSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = hdrSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (hdrSize h) = A at hsz ⊢
      try generalize hdrSize h = SH at hsz ⊢
      try rw [show (0 : w64) = W64 0 from rfl]
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    subst hrc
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
    isplitl [state Header unknownFields sizeCache HUs]
    · unfold compactRespOwnP
      iexists (etcdserverpb.CompactionResponse.mk st _ us _)
      isplitl [state Header unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      simp only [optHdr]
      try iframe #
      try iframe
      try (iexists du; iexact HUs)
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · iintro %Hc
      first
        | iexact Hsf
        | (unfold compactRespSubFresh
           simp only
           first
             | (iapply Hhfr
                ipureintro
                simp only [compactRespSize, optLenSize, Option.map] at Hc
                first | exact ⟨rfl, by omega⟩ | omega)
             | itrivial)

set_option maxHeartbeats 400000000 in
/-- `specHdrLent`: `wp_proof`'s uncached walk, the header by its `specLent`, the store by
`pbCacheSt_store_lent` over the whole lent reply (`compactRespLent_cells`). -/
theorem CompactionResponse.PbModelSize.wp_proofHdrLent
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSizeLent : ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG)) :
    CompactionResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) := by
  intro l c dqI dqR
  wp_start as Hlent
  iunfold compactRespLent at Hlent
  icases Hlent with ⟨%Hl, Hsubs, #Hpb, %Huf⟩
  iunfold compactRespSubsLent at Hsubs
  icases Hsubs with ⟨%ph, #HH, Hh⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, u⟩
  all_goals simp only [optHdrLent] at Huf Hul ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       try wp_auto
       try simp only [Hph, decide_true, Bool.not_true]
       try wp_auto)
    | (iunfold hdrLent at Hh
       icases Hh with ⟨%Hphn, Hhr⟩
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSizeLent ph _ dqI dqR) $$ [$Hpkg Hhr] as %k1 ⟨%Hk1L, Hh⟩
       · iunfold hdrLent
         isplitr
         · ipureintro; exact Hphn
         iexact Hhr
       have Hk1 := fun (_ : false = false ∨ false = true) => Hk1L
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `compactRespSize`, from the sub-messages' sizes, when it fits an `int`
    have key : compactRespSize rc < 2 ^ 63 → sint.Z M = compactRespSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      simp only [compactRespSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = hdrSize h := by
             have := Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (hdrSize h) = A at hsz ⊢
      try generalize hdrSize h = SH at hsz ⊢
      try rw [show (0 : w64) = W64 0 from rfl]
      simp only [W64, ← BitVec.ofInt_add]
      rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
      omega
    subst hrc
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    first
      | imod pbCacheSt_store_lent etcdserverpb.CompactionResponse l _ γ sc' o' _ _
          (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
            (key hsz)) _ _ (compactRespLent_cells l dqI dqR _)
          $$ Ho [Hh] with ⟨HR, %o'', Ho⟩
      | imod pbCacheSt_store_lent etcdserverpb.CompactionResponse l _ γ sc' o' _ _
          (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
            (key hsz)) _ _ (compactRespLent_cells l dqI dqR _)
          $$ Ho [] with ⟨HR, %o'', Ho⟩
    · iunfold compactRespLent
      isplitr
      · ipureintro; exact Hl
      isplitl
      · iunfold compactRespSubsLent
        simp only [optHdrLent]
        iexists _
        iframe HH
        all_goals first | iexact Hh | (ipureintro; first | assumption | rfl | trivial) | skip
      isplitr
      · iexact Hpb
      · ipureintro; exact Huf
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    iframe HR
    ipureintro; exact key


end proof

end EtcdGrove
end Perennial
