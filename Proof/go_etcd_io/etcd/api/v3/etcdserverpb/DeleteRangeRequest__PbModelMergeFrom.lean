/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeRequest__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`), then `src`'s unknown fields appended; `delRangeReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeRequest__PbModelMergeFrom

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

theorem DeleteRangeRequest.PbModelMergeFrom.wp_proof :
    DeleteRangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold delRangeReqDecSt at Hst
  icases Hst with ⟨%v, Hl, HB1, HB2, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold delRangeReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold delRangeReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold delRangeReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #HS1, #HS2⟩
  iunfold delRangeReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %HSl1 := ownSlice_len _ _ _ $$ HS1
  ihave %HSl2 := ownSlice_len _ _ _ $$ HS2
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  have hz1 : cs.key = [] ↔ ¬ sint.Z (W64 0) < sint.Z s1.len := by
    constructor
    · intro h; rw [h] at HSl1; simp at HSl1; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  have hz2 : cs.rangeEnd = [] ↔ ¬ sint.Z (W64 0) < sint.Z s2.len := by
    constructor
    · intro h; rw [h] at HSl2; simp at HSl2; word
    · intro h; apply List.eq_nil_of_length_eq_zero; word
  rcases cs with ⟨f1, f2, f3, u⟩
  simp only at hz1 HSl1 hz2 HSl2 Hul Huf ⊢
  wp_if_destruct
  all_goals (try (wp_apply (wp_slice_literal_nonnull (V := w8) [])
                  isplitr
                  · ipureintro; rfl
                  iintro %p1 %Hp1 ⟨Hsl1, Hslc1⟩
                  wp_auto
                  wp_apply wp_slice_append $$ [$Hsl1 $Hslc1 $HS1] as %d1 ⟨HB1', -, -⟩
                  iclear HB1
                  ihave HB1' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f1 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl1; word) $$ HB1'
                  try wp_auto))
  all_goals wp_if_destruct
  all_goals (try (wp_apply (wp_slice_literal_nonnull (V := w8) [])
                  isplitr
                  · ipureintro; rfl
                  iintro %p2 %Hp2 ⟨Hsl2, Hslc2⟩
                  wp_auto
                  wp_apply wp_slice_append $$ [$Hsl2 $Hslc2 $HS2] as %d2 ⟨HB2', -, -⟩
                  iclear HB2
                  ihave HB2' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f2 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl2; word) $$ HB2'
                  try wp_auto))
  all_goals wp_if_destruct
  -- the unknown fields
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged message
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold delRangeReqDecSt delRangeReqMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil, List.nil_append]
    first
      | (have hne : ¬ f1 = [] := fun h => hz1.mp h (by assumption)
         simp only [hne, ite_false])
      | (have he : f1 = [] := hz1.mpr (by assumption)
         simp only [he, ite_true])
    first
      | (have hne : ¬ f2 = [] := fun h => hz2.mp h (by assumption)
         simp only [hne, ite_false])
      | (have he : f2 = [] := hz2.mpr (by assumption)
         simp only [he, ite_true])
    iframe
    try (ipureintro; simp_all)

end proof

end EtcdGrove
end Perennial
