/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AuthRoleRevokePermissionRequest__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`), then `src`'s unknown fields appended; `authRoleRevokePermissionReqMergeC`. Each
field's `if` is joined (`wp_join`) into the struct merged so far (its fields' values, the bytes fields' and
unknown fields' ownership), so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AuthRoleRevokePermissionRequest__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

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

set_option maxHeartbeats 400000000 in
theorem AuthRoleRevokePermissionRequest.PbModelMergeFrom.wp_proof :
    AuthRoleRevokePermissionRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold authRoleRevokePermissionReqDecSt at Hst
  icases Hst with ⟨%v, Hl, HB2, HB3, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold authRoleRevokePermissionReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold authRoleRevokePermissionReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold authRoleRevokePermissionReqCells at Hc
  icases Hc with ⟨%s2, %s3, #Hf, #HS2, #HS3⟩
  iunfold authRoleRevokePermissionReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %HSl2 := ownSlice_len _ _ _ $$ HS2
  ihave %HSl3 := ownSlice_len _ _ _ $$ HS3
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨f1, f2, f3, u⟩
  simp only at HSl2 HSl3 Hul Huf ⊢
  -- the fields: each `if` joined into the struct merged so far
  -- `Role`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ v1 : etcdserverpb.AuthRoleRevokePermissionRequest, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB2" ∷ v1.Key' ↦* c.key ∗ "HB3" ∷ v1.RangeEnd' ↦* c.rangeEnd ∗
        "Hu" ∷ v1.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v1.Role' = (if f1 = [] then c.role else f1)⌝)
      with [Hl m src HB2 HB3 Hu Hucap] as ⟨%v1, Hl, m, src, HB2, HB3, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = [] from fun h => (show f1.length ≠ 0 by word) (by rw [h]; rfl))).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = [] from fun h => (show f1.length ≠ 0 by word) (by rw [h]; rfl))).symm)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))).symm)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = [] from fun h => (show f1.length ≠ 0 by word) (by rw [h]; rfl))).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = [] from fun h => (show f1.length ≠ 0 by word) (by rw [h]; rfl))).symm)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))).symm)
                done)))
  -- `Key`
  all_goals
    wp_join iprop(∃ v2 : etcdserverpb.AuthRoleRevokePermissionRequest, "Hl" ∷ l ↦ v2 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB2" ∷ v2.Key' ↦* (if f2 = [] then c.key else f2) ∗ "HB3" ∷ v2.RangeEnd' ↦* c.rangeEnd ∗
        "Hu" ∷ v2.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v2.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v2.Role' = (if f1 = [] then c.role else f1)⌝)
      with [Hl m src HB2 HB3 Hu Hucap] as ⟨%v2, Hl, m, src, HB2, HB3, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p2 %Hp2 ⟨Hsl2, Hslc2⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl2 $Hslc2 $HS2] as %d2 ⟨HB2', -, -⟩
           iclear HB2
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HSl2; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HSl2; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p2 %Hp2 ⟨Hsl2, Hslc2⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl2 $Hslc2 $HS2] as %d2 ⟨HB2', -, -⟩
           iclear HB2
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HSl2; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f2 = [] by intro h; subst h; simp at HSl2; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f2 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ v3 : etcdserverpb.AuthRoleRevokePermissionRequest, "Hl" ∷ l ↦ v3 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB2" ∷ v3.Key' ↦* (if f2 = [] then c.key else f2) ∗ "HB3" ∷ v3.RangeEnd' ↦* (if f3 = [] then c.rangeEnd else f3) ∗
        "Hu" ∷ v3.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v3.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v3.Role' = (if f1 = [] then c.role else f1)⌝)
      with [Hl m src HB2 HB3 Hu Hucap] as ⟨%v3, Hl, m, src, HB2, HB3, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p3 %Hp3 ⟨Hsl3, Hslc3⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl3 $Hslc3 $HS3] as %d3 ⟨HB3', -, -⟩
           iclear HB3
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HSl3; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HSl3; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p3 %Hp3 ⟨Hsl3, Hslc3⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl3 $Hslc3 $HS3] as %d3 ⟨HB3', -, -⟩
           iclear HB3
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HSl3; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f3 = [] by intro h; subst h; simp at HSl3; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f3 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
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
    unfold authRoleRevokePermissionReqDecSt
    iexists _
    iframe Hl
    simp only [authRoleRevokePermissionReqMergeC, List.append_nil]
    iframe
    try (ipureintro; exact Hv)

end proof

end EtcdGrove
end Perennial
