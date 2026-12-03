/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeRequest__PbModelSize.lean`: cached, the size cache is loaded (from `pbMsg`'s
invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each
non-zero field adds its tag (one byte) and value (`pbcodec.SizeVarint`, a `bytes` field's length too),
then the unknown fields' length: `delRangeReqSize`; the cache is stored.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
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
  -- the size, field by field
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨f1, f2, f3, u⟩
  all_goals simp only at Huf HBl1 HBl2 Hul ⊢
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint))
  all_goals (try wp_auto)
  all_goals
    have hbl1 : uint.nat s1.len = f1.length := models_lab.pbcodec.uintOfSint _ _ HBl1
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hb1 : varintSize (uint.nat (W64 1)) = 1 := by
      simp [uint.nat, varintSize, Wire.varintEnc_lt128]
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `delRangeReqSize`, field by field, when it fits an `int`
    have key : delRangeReqSize rc < 2 ^ 63 → sint.Z M = delRangeReqSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      have h00 : sint.Z (W64 0) = 0 := rfl
      have hz1 : f1 = [] ↔ sint.Z s1.len = 0 := by
        constructor
        · intro h; subst h; simp at HBl1; word
        · intro h; apply List.eq_nil_of_length_eq_zero; word
      have hz2 : f2 = [] ↔ sint.Z s2.len = 0 := by
        constructor
        · intro h; subst h; simp at HBl2; word
        · intro h; apply List.eq_nil_of_length_eq_zero; word
      have hw0 : (W64 0 : w64) = 0 := rfl
      simp only [delRangeReqSize, EtcdPb.lenSize, hz1, hz2, hw0, Bool.false_eq_true, ite_true, ite_false] at hsz ⊢
      have hb1' : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
      try simp only [hb1, hb1'] at hsz ⊢
      try simp only [hw0] at *
      all_goals (try (exfalso; contradiction))
      all_goals (by_cases hk1 : sint.Z s1.len = 0 <;> simp only [hk1, ite_true, ite_false] at hsz ⊢)
      all_goals (by_cases hk2 : sint.Z s2.len = 0 <;> simp only [hk2, ite_true, ite_false] at hsz ⊢)
      all_goals (try (exfalso; omega))
      all_goals
        try rw [hbl1]
        try rw [hbl2]
        rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
        try rw [models_lab.pbcodec.w64OfNat s1.len f1.length hbl1]
        try rw [models_lab.pbcodec.w64OfNat s2.len f2.length hbl2]
        try generalize varintSize f1.length = A1 at hsz ⊢
        try generalize varintSize f2.length = A2 at hsz ⊢
        try rw [show (0 : w64) = W64 0 from rfl]
        simp only [W64, ← BitVec.ofInt_add]
        rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
        omega
    subst hrc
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
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨f1, f2, f3, u⟩
  rcases sv with ⟨st, s1, s2, X3, us, S⟩
  simp only at hX3 Huf Hsc HBl1 HBl2 Hul hcached hrc ⊢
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
  -- the size, field by field
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint))
  all_goals (try wp_auto)
  all_goals
    have hbl1 : uint.nat s1.len = f1.length := models_lab.pbcodec.uintOfSint _ _ HBl1
    have hbl2 : uint.nat s2.len = f2.length := models_lab.pbcodec.uintOfSint _ _ HBl2
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hb1 : varintSize (uint.nat (W64 1)) = 1 := by
      simp [uint.nat, varintSize, Wire.varintEnc_lt128]
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : delRangeReqSize rc < 2 ^ 63 → sint.Z M = delRangeReqSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      have h00 : sint.Z (W64 0) = 0 := rfl
      have hz1 : f1 = [] ↔ sint.Z s1.len = 0 := by
        constructor
        · intro h; subst h; simp at HBl1; word
        · intro h; apply List.eq_nil_of_length_eq_zero; word
      have hz2 : f2 = [] ↔ sint.Z s2.len = 0 := by
        constructor
        · intro h; subst h; simp at HBl2; word
        · intro h; apply List.eq_nil_of_length_eq_zero; word
      have hw0 : (W64 0 : w64) = 0 := rfl
      simp only [delRangeReqSize, EtcdPb.lenSize, hz1, hz2, hw0, Bool.false_eq_true, ite_true, ite_false] at hsz ⊢
      have hb1' : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
      try simp only [hb1, hb1'] at hsz ⊢
      try simp only [hw0] at *
      all_goals (try (exfalso; contradiction))
      all_goals (by_cases hk1 : sint.Z s1.len = 0 <;> simp only [hk1, ite_true, ite_false] at hsz ⊢)
      all_goals (by_cases hk2 : sint.Z s2.len = 0 <;> simp only [hk2, ite_true, ite_false] at hsz ⊢)
      all_goals (try (exfalso; omega))
      all_goals
        try rw [hbl1]
        try rw [hbl2]
        rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
        try rw [models_lab.pbcodec.w64OfNat s1.len f1.length hbl1]
        try rw [models_lab.pbcodec.w64OfNat s2.len f2.length hbl2]
        try generalize varintSize f1.length = A1 at hsz ⊢
        try generalize varintSize f2.length = A2 at hsz ⊢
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
