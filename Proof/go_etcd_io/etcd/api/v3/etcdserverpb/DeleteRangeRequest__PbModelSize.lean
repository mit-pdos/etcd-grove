/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too),
the running size joined after each field (`wp_join`, the `pbSz_*` steps, as `PutRequest`'s), then the
unknown fields' length: `delRangeReqSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSizeStep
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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem DeleteRangeRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    DeleteRangeRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := delRangeReqRoC_cells l c $$ Hro
  iunfold delRangeReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold delRangeReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
  iunfold delRangeReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold delRangeReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.DeleteRangeRequest l c.uf (delRangeReqSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.DeleteRangeRequest l c.uf γ sc o (delRangeReqSize c) fr $$ Ho Hset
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
      intro h hsz
      have hfr : fr = true := by
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨hsc, -⟩ := Hfsc hfr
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
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝) at next with [n] as ⟨%nv1, n, %Hn1⟩
    · wp_if_destruct
      · try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_lenX _ _ c.key s1.len _ HBl1 (by assumption) (by unfold delRangeReqSize; omega) Hn0
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_len0 _ _ c.key s1.len _ HBl1 (by assumption) Hn0
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd : Nat) : Int)⌝) at next with [n] as ⟨%nv2, n, %Hn2⟩
    · wp_if_destruct
      · try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_lenX _ _ c.rangeEnd s2.len _ HBl2 (by assumption) (by unfold delRangeReqSize; omega) Hn1
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_len0 _ _ c.rangeEnd s2.len _ HBl2 (by assumption) Hn1
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd + (if c.prevKv then 2 else 0) : Nat) : Int)⌝) at next with [n] as ⟨%nv3, n, %Hn3⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.prevKv := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd) false _ rfl Hn2
      · try wp_auto
        wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd) true _ rfl (by simp only [delRangeReqSize, ← hgb]; omega) Hn2 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd) true _ rfl (by simp only [delRangeReqSize, ← hgb]; omega) Hn2
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : delRangeReqSize c < 2 ^ 63 → sint.Z M = delRangeReqSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by simp only [delRangeReqSize]; omega) Hn3
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    imod pbCacheSt_store_set etcdserverpb.DeleteRangeRequest l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro
      intro _ hsz
      exact key hsz
    · iintro %Hc
      unfold delRangeReqFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

set_option maxHeartbeats 40000000 in
theorem DeleteRangeRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    DeleteRangeRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold delRangeReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold delRangeReqOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
  ihave %HBl1 := ownSlice_len _ _ _ $$ HB1
  ihave %HBl2 := ownSlice_len _ _ _ $$ HB2
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨hX3, Huf⟩ := Hvals
  rcases sv with ⟨st, s1, s2, X3, us, S⟩
  simp only at hX3 Huf Hsc HBl1 HBl2 Hul hcached ⊢
  subst X3 S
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
  · have hsc := hcached rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold delRangeReqOwnAt delRangeReqOwnV
      iexists (etcdserverpb.DeleteRangeRequest.mk st s1 s2 _ us _)
      isplitl [state Key RangeEnd PrevKv unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    ipureintro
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
  -- the size, field by field: the running size joined after each field (`wp_join`), the sum of
  -- the fields so far (`pbSz_*`)
  all_goals try wp_auto
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 : Nat) : Int)⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  all_goals imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ m with #m
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key : Nat) : Int)⌝ ∗
          "Key" ∷ l.[etcdserverpb.DeleteRangeRequest, go!"Key"] ↦ s1) at next with [n Key] as ⟨%nv1, n, %Hn1, Key⟩
    · wp_if_destruct
      · try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_lenX _ _ c.key s1.len _ HBl1 (by assumption) (by unfold delRangeReqSize; omega) Hn0
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_len0 _ _ c.key s1.len _ HBl1 (by assumption) Hn0
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd : Nat) : Int)⌝ ∗
          "RangeEnd" ∷ l.[etcdserverpb.DeleteRangeRequest, go!"RangeEnd"] ↦ s2) at next with [n RangeEnd] as ⟨%nv2, n, %Hn2, RangeEnd⟩
    · wp_if_destruct
      · try wp_auto
        wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_lenX _ _ c.rangeEnd s2.len _ HBl2 (by assumption) (by unfold delRangeReqSize; omega) Hn1
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_len0 _ _ c.rangeEnd s2.len _ HBl2 (by assumption) Hn1
  all_goals
    wp_join iprop(∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn" ∷ ⌜delRangeReqSize c < 2 ^ 63 → sint.Z nv = ((0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd + (if c.prevKv then 2 else 0) : Nat) : Int)⌝ ∗
          "PrevKv" ∷ l.[etcdserverpb.DeleteRangeRequest, go!"PrevKv"] ↦ c.prevKv) at next with [n PrevKv] as ⟨%nv3, n, %Hn3, PrevKv⟩
    · try wp_auto
      obtain ⟨gb, hgb⟩ : ∃ gb, gb = c.prevKv := ⟨_, rfl⟩
      rw [← hgb]
      wp_if_destruct
      · try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        exact pbSz_bool0 _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd) false _ rfl Hn2
      · try wp_auto
        wp_apply wp_EncodeBool; wp_apply wp_SizeVarint
        try wp_auto
        first | wp_join_done | skip
        iexists _
        iframe
        ipureintro
        first | exact pbSz_boolX _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd) true _ rfl (by simp only [delRangeReqSize, ← hgb]; omega) Hn2 | exact pbSz_boolX' _ (0 + EtcdPb.lenSize c.key + EtcdPb.lenSize c.rangeEnd) true _ rfl (by simp only [delRangeReqSize, ← hgb]; omega) Hn2
  -- the unknown fields, then the cache
  all_goals try wp_auto
  all_goals
    have hul : uint.nat us.len = c.uf.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : delRangeReqSize c < 2 ^ 63 → sint.Z M = delRangeReqSize c := by
      rw [hM]
      exact pbSz_end _ _ c.uf _ us.len hul (by simp only [delRangeReqSize]; omega) Hn3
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
    isplitl
    · unfold delRangeReqOwnAt delRangeReqOwnV
      iexists (etcdserverpb.DeleteRangeRequest.mk st s1 s2 _ us _)
      isplitl [state Key RangeEnd PrevKv unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    ipureintro
    intro hsz
    exact ⟨key hsz, cacheStore_of_sum M _ _
      (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
