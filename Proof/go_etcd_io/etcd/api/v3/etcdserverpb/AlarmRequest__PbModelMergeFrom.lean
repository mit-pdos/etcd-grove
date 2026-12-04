/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AlarmRequest__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`), then `src`'s unknown fields appended; `alarmReqMergeC`. Each
field's `if` is joined (`wp_join`) into the struct merged so far (its fields' values, the bytes fields' and
unknown fields' ownership), so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmRequest__PbModelMergeFrom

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
theorem AlarmRequest.PbModelMergeFrom.wp_proof :
    AlarmRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold alarmReqDecSt at Hst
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
    unfold alarmReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold alarmReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold alarmReqCells at Hc
  icases Hc with #Hf
  iunfold alarmReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨f1, f2, f3, u⟩
  simp only at  Hul Huf ⊢
  -- the fields: each `if` joined into the struct merged so far
  -- `Action`
  all_goals
    wp_join iprop(∃ v1 : etcdserverpb.AlarmRequest, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗

        "Hu" ∷ v1.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v1.Action' = (if f1 = 0 then c.action else f1) ∧ v1.MemberID' = c.memberID ∧ v1.Alarm' = c.alarm⌝)
      with [Hl m src Hu Hucap] as ⟨%v1, Hl, m, src, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2.1, Hs.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2.1, Hs.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2.1, Hs.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2.1, Hs.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2.1, Hs.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2.1, Hs.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2.1, Hs.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2.1, Hs.2.2⟩)
                done)))
  -- `MemberID`
  all_goals
    wp_join iprop(∃ v2 : etcdserverpb.AlarmRequest, "Hl" ∷ l ↦ v2 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗

        "Hu" ∷ v2.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v2.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v2.Action' = (if f1 = 0 then c.action else f1) ∧ v2.MemberID' = (if f2 = 0 then c.memberID else f2) ∧ v2.Alarm' = c.alarm⌝)
      with [Hl m src Hu Hucap] as ⟨%v2, Hl, m, src, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm, Hv.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm, Hv.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm, Hv.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm, Hv.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2⟩)
                done)))
  -- `Alarm`
  all_goals
    wp_join iprop(∃ v3 : etcdserverpb.AlarmRequest, "Hl" ∷ l ↦ v3 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗

        "Hu" ∷ v3.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v3.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v3.Action' = (if f1 = 0 then c.action else f1) ∧ v3.MemberID' = (if f2 = 0 then c.memberID else f2) ∧ v3.Alarm' = (if f3 = 0 then c.alarm else f3)⌝)
      with [Hl m src Hu Hucap] as ⟨%v3, Hl, m, src, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f3 = 0 by assumption)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f3 = 0 by assumption)).symm⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f3 = 0 by assumption)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f3 = 0 by assumption)).symm⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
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
    unfold alarmReqDecSt
    iexists _
    iframe Hl
    simp only [alarmReqMergeC, List.append_nil]
    iframe
    try (ipureintro; exact Hv)

end proof

end EtcdGrove
end Perennial
