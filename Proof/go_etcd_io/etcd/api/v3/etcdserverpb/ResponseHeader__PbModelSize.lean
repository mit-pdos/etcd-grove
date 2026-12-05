/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/ResponseHeader__PbModelSize.lean`: as
`PutRequest`'s frozen one (`PutRequest__PbModelSize.lean`), over five varint fields.
-/
module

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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 40000000 in
theorem ResponseHeader.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := hdrRoC_cells l c $$ Hro
  iunfold hdrRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold hdrCells at Hc
  iunfold hdrFields at Hc
  icases Hc with ⟨#H1, #H2, #H3, #H4, #H5⟩
  iunfold hdrFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.ResponseHeader l c.uf (hdrSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.ResponseHeader l c.uf γ sc o (hdrSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨x1, x2, x3, x4, x5, u⟩
  all_goals simp only at Huf Hul ⊢
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    -- the size computed: `hdrSize`, field by field, when it fits an `int`
    have key : hdrSize rc < 2 ^ 63 → sint.Z M = hdrSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      have hw0 : (W64 0 : w64) = 0 := rfl
      simp only [hdrSize, varSize] at hsz ⊢
      try simp only [hw0] at *
      try simp only [ite_true, ite_false, ↓reduceIte] at hsz ⊢
      all_goals first
        | (by_cases hx1 : x1 = 0 <;> simp only [hx1, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx2 : x2 = 0 <;> simp only [hx2, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx3 : x3 = 0 <;> simp only [hx3, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx4 : x4 = 0 <;> simp only [hx4, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx5 : x5 = 0 <;> simp only [hx5, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals (try (exfalso; contradiction))
      all_goals
        rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
        try generalize varintSize (uint.nat x1) = C1 at hsz ⊢
        try generalize varintSize (uint.nat x2) = C2 at hsz ⊢
        try generalize varintSize (uint.nat x3) = C3 at hsz ⊢
        try generalize varintSize (uint.nat x4) = C4 at hsz ⊢
        try generalize varintSize (uint.nat x5) = C5 at hsz ⊢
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
    imod pbCacheSt_store_set etcdserverpb.ResponseHeader l _ γ sc' o' _ _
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
      unfold hdrFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2


set_option maxHeartbeats 40000000 in
/-- `specLent`: the uncached walk of `wp_proof`, over the lent fields; the store keeps the invariant by
`pbCacheSt_store_lent` (the flag, if set, froze cells that agree with the lent ones: `hdrFieldsQ_cells`). -/
theorem ResponseHeader.PbModelSize.wp_proofLent
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG) := by
  intro l c dqI dqR
  wp_start as Hlent
  iunfold hdrLent at Hlent
  icases Hlent with ⟨%Hl, Hf, #Hpb, %Huf⟩
  iunfold hdrFieldsQ at Hf
  icases Hf with ⟨H1, H2, H3, H4, H5⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- the size, field by field
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x1, x2, x3, x4, x5, u⟩
  simp only at Huf Hul ⊢
  wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : hdrSize rc < 2 ^ 63 → sint.Z M = hdrSize rc := by
      intro hsz
      subst hM hrc
      try clear Hif
      have hw0 : (W64 0 : w64) = 0 := rfl
      simp only [hdrSize, varSize] at hsz ⊢
      try simp only [hw0] at *
      try simp only [ite_true, ite_false, ↓reduceIte] at hsz ⊢
      all_goals first
        | (by_cases hx1 : x1 = 0 <;> simp only [hx1, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx2 : x2 = 0 <;> simp only [hx2, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx3 : x3 = 0 <;> simp only [hx3, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx4 : x4 = 0 <;> simp only [hx4, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals first
        | (by_cases hx5 : x5 = 0 <;> simp only [hx5, ite_true, ite_false] at hsz ⊢)
        | skip
      all_goals (try (exfalso; contradiction))
      all_goals
        rw [models_lab.pbcodec.w64OfNat us.len u.length hul]
        try generalize varintSize (uint.nat x1) = C1 at hsz ⊢
        try generalize varintSize (uint.nat x2) = C2 at hsz ⊢
        try generalize varintSize (uint.nat x3) = C3 at hsz ⊢
        try generalize varintSize (uint.nat x4) = C4 at hsz ⊢
        try generalize varintSize (uint.nat x5) = C5 at hsz ⊢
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
    imod pbCacheSt_store_lent etcdserverpb.ResponseHeader l _ γ sc' o' _ _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) _ _ (hdrFieldsQ_cells l dqI dqR _)
        $$ Ho [H1 H2 H3 H4 H5] with ⟨Hf, %o'', Ho⟩
    · iunfold hdrFieldsQ; iframe H1 H2 H3 H4 H5
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro
      exact key
    · iunfold hdrLent
      iframe Hf Hpb
      isplitr
      · ipureintro; exact Hl
      · ipureintro; exact Huf

end proof

end EtcdGrove
end Perennial
