/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberPromoteRequest__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`), then `src`'s unknown fields appended; `memberPromoteReqMergeC`. Each
field's `if` is joined (`wp_join`) into the struct merged so far (its fields' values, the bytes fields' and
unknown fields' ownership), so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberPromoteRequest__PbModelMergeFrom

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
theorem MemberPromoteRequest.PbModelMergeFrom.wp_proof :
    MemberPromoteRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold memberPromoteReqDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold memberPromoteReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold memberPromoteReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold memberPromoteReqCells at Hc
  icases Hc with #Hf
  iunfold memberPromoteReqFields at Hf
  icases Hf with #HF1
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨f1, u⟩
  simp only at  Hul Huf ⊢
  -- the fields: each `if` joined into the struct merged so far
  -- `ID`
  all_goals
    wp_join iprop(∃ v1 : etcdserverpb.MemberPromoteRequest, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗

        "Hu" ∷ v1.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v1.ID' = (if f1 = 0 then c.id else f1)⌝)
      with [Hl m src Hu Hucap] as ⟨%v1, Hl, m, src, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = 0 by assumption)).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = 0 by assumption)).symm)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = 0 by assumption)).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (if_neg (show ¬ f1 = 0 by assumption)).symm)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact (Hs).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm)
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
    unfold memberPromoteReqDecSt
    iexists _
    iframe Hl
    simp only [memberPromoteReqMergeC, List.append_nil]
    iframe
    try (ipureintro; exact Hv)

end proof

end EtcdGrove
end Perennial
