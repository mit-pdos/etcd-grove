/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeStreamResponse__PbModelSize.lean`: as `PutRequest`'s
(`PutRequest__PbModelSize.lean`), each present sub-message's size by its own `PbModelSize(cached)` (under
its witness, the parent's, when cached), the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeStreamResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestFresh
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

instance rangeStreamResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem rangeStreamRespFresh_split (l : Loc) (c : RangeStreamRespC) (ph : Loc) (fr : Bool) :
    (l.[etcdserverpb.RangeStreamResponse, go!"RangeResponse"] ↦□ ph : IProp GF) -∗
      (if fr then rangeStreamRespFresh l c else True) -∗
      (if fr then guardF (rangeStreamRespSize c) (pbFresh etcdserverpb.RangeStreamResponse l c.uf (rangeStreamRespSize c)) else True) ∗
      (if fr then rangeStreamRespSubFresh ph c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold rangeStreamRespFresh
    iintro #HH ⟨#Hpf, %ph', #HH', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    subst e1
    iframe Hpf Hsf

theorem rangeStreamRespSubFresh_rr (ph : Loc) (h : RangeRespC) (u : List w8) (fr : Bool) :
    (if fr then rangeStreamRespSubFresh (GF := GF) ph ⟨some h, u⟩ else True) ⊢
      (if fr then guardF (rangeRespSize h) (rangeRespFresh ph h) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold rangeStreamRespSubFresh; iintro H; iexact H

theorem rangeStreamRespSubFresh_rr' (ph : Loc) (h : RangeRespC) (u : List w8) :
    rangeStreamRespSubFresh (GF := GF) ph ⟨some h, u⟩ ⊢ guardF (rangeRespSize h) (rangeRespFresh ph h) := by
  unfold rangeStreamRespSubFresh; iintro H; iexact H

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem RangeStreamResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RRSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG)) :
    RangeStreamResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := rangeStreamRespRoC_cells l c $$ Hro
  iunfold rangeStreamRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold rangeStreamRespSubs at Hsubs
  icases Hsubs with ⟨%ph, #HH, #Hh⟩
  ihave ⟨Hpf, #Hsf⟩ := rangeStreamRespFresh_split l c ph fr $$ HH Hfr
  ihave Hpf := guardF_ite fr (rangeStreamRespSize c) (pbFresh etcdserverpb.RangeStreamResponse l c.uf (rangeStreamRespSize c)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.RangeStreamResponse l c.uf (rangeStreamRespSize c)
    (fr && decide (rangeStreamRespSize c < 2 ^ 63)) $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.RangeStreamResponse l c.uf γ sc o (rangeStreamRespSize c)
    (fr && decide (rangeStreamRespSize c < 2 ^ 63)) $$ Ho Hset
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
      obtain ⟨hsc, -⟩ := Hfsc (guardFr (hcf rfl) hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, u⟩
  all_goals simp only [optRangeResp] at Huf Hul ⊢
  -- `RangeResponse`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold rangeRespRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhg := rangeStreamRespSubFresh_rr ph h u fr $$ Hsf
       ihave #Hhf := guardF_ite fr (rangeRespSize h) (rangeRespFresh ph h) $$ Hhg
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_RRSize ph h _ (fr && decide (rangeRespSize h < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `rangeStreamRespSize`, from the sub-messages' sizes, when it fits an `int`
    have key : rangeStreamRespSize rc < 2 ^ 63 → sint.Z M = rangeStreamRespSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      simp only [rangeStreamRespSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = rangeRespSize h := by
             have := Hk1 (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (rangeRespSize h) = A at hsz ⊢
      try generalize rangeRespSize h = SH at hsz ⊢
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
    imod pbCacheSt_store_set etcdserverpb.RangeStreamResponse l _ γ sc' o' _ _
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
        unfold rangeStreamRespFresh
        isplitl [Hrf]
        · iapply guardF_intro
          iintro %h1
          unfold pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact h1
        iexists _
        iframe HH
        unfold rangeStreamRespSubFresh
        simp only
        first
          | (iapply guardF_intro; iintro %h1; iapply Hhfr; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
          | itrivial

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem rangeStreamRespOwnPre_split (sc : w32) (ph : Loc) (c : RangeStreamRespC) (cached : Bool) :
    (if cached then ⌜rangeStreamRespSize c < 2 ^ 63 → sc = cacheStore (rangeStreamRespSize c)⌝ ∗ rangeStreamRespSubFresh (GF := GF) ph c else True) ⊢
      ⌜cached = true → rangeStreamRespSize c < 2 ^ 63 → sc = cacheStore (rangeStreamRespSize c)⌝ ∗
        (if cached then rangeStreamRespSubFresh ph c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem RangeStreamResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_RRSize : RangeResponse.PbModelSize.spec (GF := GF) (hG := hG)) :
    RangeStreamResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := rangeStreamRespOwnPre_split sc ph c cached $$ Hpre
  iunfold rangeStreamRespOwnP at Hown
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
    · unfold rangeStreamRespOwnP
      iexists (etcdserverpb.RangeStreamResponse.mk st ph us _)
      isplitl [state RangeResponse unknownFields sizeCache]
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
      have hsc := hsc hsz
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
    · iexact Hsf
  -- the size: each present sub-message's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, u⟩
  all_goals simp only [optRangeResp] at Huf Hul ⊢
  -- `RangeResponse`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold rangeRespRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | (wp_apply (wp_RRSize ph h false false (fun h => by cases h)) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial)
         | (wp_apply (wp_RRSize ph h true (true && decide (rangeRespSize h < 2 ^ 63)) (fun h h' => guardFr h h')) $$ [$Hpkg $Hh] as %k1 ⟨%Hk1, Hhfr⟩
            · iapply (guardF_ite true (rangeRespSize h) (rangeRespFresh ph h))
              simp only [↓reduceIte]; iapply rangeStreamRespSubFresh_rr'; iexact Hsf)
       wp_apply wp_SizeVarint
       try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : rangeStreamRespSize rc < 2 ^ 63 → sint.Z M = rangeStreamRespSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      simp only [rangeStreamRespSize, optLenSize, Option.map] at hsz ⊢
      try (have e1 : uint.nat k1 = rangeRespSize h := by
             have := Hk1 (by omega)
             word
           rw [e1, models_lab.pbcodec.w64OfNat k1 _ e1])
      rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
      try generalize varintSize (rangeRespSize h) = A at hsz ⊢
      try generalize rangeRespSize h = SH at hsz ⊢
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
    isplitl [state RangeResponse unknownFields sizeCache HUs]
    · unfold rangeStreamRespOwnP
      iexists (etcdserverpb.RangeStreamResponse.mk st _ us _)
      isplitl [state RangeResponse unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      simp only [optRangeResp]
      try iframe #
      try iframe
      try (iexists du; iexact HUs)
    isplitr
    · ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
    · first
        | iexact Hsf
        | (unfold rangeStreamRespSubFresh
           simp only
           first
             | (iapply guardF_intro; iintro %h1; iapply Hhfr; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
             | itrivial)

end proof

end EtcdGrove
end Perennial
