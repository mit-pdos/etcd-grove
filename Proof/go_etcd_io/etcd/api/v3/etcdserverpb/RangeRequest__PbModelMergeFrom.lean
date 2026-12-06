/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/RangeRequest__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`), then `src`'s unknown fields appended; `rangeReqMergeC`. Each
field's `if` is joined (`wp_join`) into the struct merged so far (its fields' values, the bytes fields' and
unknown fields' ownership), so the code after it is proved once.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeRequest__PbModelMergeFrom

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
theorem RangeRequest.PbModelMergeFrom.wp_proof :
    RangeRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold rangeReqDecSt at Hst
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
    unfold rangeReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold rangeReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold rangeReqCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #HS1, #HS2⟩
  iunfold rangeReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5, #HF6, #HF7, #HF8, #HF9, #HF10, #HF11, #HF12, #HF13⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %HSl1 := ownSlice_len _ _ _ $$ HS1
  ihave %HSl2 := ownSlice_len _ _ _ $$ HS2
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, u⟩
  simp only at HSl1 HSl2 Hul Huf ⊢
  -- the fields: each `if` joined into the struct merged so far
  -- `Key`
  all_goals
    wp_join iprop(∃ v1 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v1.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v1.RangeEnd' c.rangeEnd ∗
        "Hu" ∷ v1.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v1.Limit' = c.limit ∧ v1.Revision' = c.revision ∧ v1.SortOrder' = c.sortOrder ∧ v1.SortTarget' = c.sortTarget ∧ v1.Serializable' = c.serializable ∧ v1.KeysOnly' = c.keysOnly ∧ v1.CountOnly' = c.countOnly ∧ v1.MinModRevision' = c.minModRevision ∧ v1.MaxModRevision' = c.maxModRevision ∧ v1.MinCreateRevision' = c.minCreateRevision ∧ v1.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v1, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p1 %Hp1 ⟨Hsl1, Hslc1⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl1 $Hslc1 $HS1] as %d1 ⟨HB1', -, -⟩
           iclear HB1
           ihave HB1' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f1 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl1; word) $$ HB1'
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HSl1; word)]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HSl1; word)]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)))
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p1 %Hp1 ⟨Hsl1, Hslc1⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl1 $Hslc1 $HS1] as %d1 ⟨HB1', -, -⟩
           iclear HB1
           ihave HB1' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f1 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl1; word) $$ HB1'
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HSl1; word)]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f1 = [] by intro h; subst h; simp at HSl1; word)]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f1 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hs)
                done)))
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ v2 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v2 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v2.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v2.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v2.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v2.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v2.Limit' = c.limit ∧ v2.Revision' = c.revision ∧ v2.SortOrder' = c.sortOrder ∧ v2.SortTarget' = c.sortTarget ∧ v2.Serializable' = c.serializable ∧ v2.KeysOnly' = c.keysOnly ∧ v2.CountOnly' = c.countOnly ∧ v2.MinModRevision' = c.minModRevision ∧ v2.MaxModRevision' = c.maxModRevision ∧ v2.MinCreateRevision' = c.minCreateRevision ∧ v2.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v2, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p2 %Hp2 ⟨Hsl2, Hslc2⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl2 $Hslc2 $HS2] as %d2 ⟨HB2', -, -⟩
           iclear HB2
           ihave HB2' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f2 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl2; word) $$ HB2'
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
           ihave HB2' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f2 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl2; word) $$ HB2'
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
  -- `Limit`
  all_goals
    wp_join iprop(∃ v3 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v3 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v3.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v3.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v3.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v3.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v3.Limit' = (if f3 = 0 then c.limit else f3) ∧ v3.Revision' = c.revision ∧ v3.SortOrder' = c.sortOrder ∧ v3.SortTarget' = c.sortTarget ∧ v3.Serializable' = c.serializable ∧ v3.KeysOnly' = c.keysOnly ∧ v3.CountOnly' = c.countOnly ∧ v3.MinModRevision' = c.minModRevision ∧ v3.MaxModRevision' = c.maxModRevision ∧ v3.MinCreateRevision' = c.minCreateRevision ∧ v3.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v3, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `Revision`
  all_goals
    wp_join iprop(∃ v4 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v4 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v4.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v4.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v4.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v4.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v4.Limit' = (if f3 = 0 then c.limit else f3) ∧ v4.Revision' = (if f4 = 0 then c.revision else f4) ∧ v4.SortOrder' = c.sortOrder ∧ v4.SortTarget' = c.sortTarget ∧ v4.Serializable' = c.serializable ∧ v4.KeysOnly' = c.keysOnly ∧ v4.CountOnly' = c.countOnly ∧ v4.MinModRevision' = c.minModRevision ∧ v4.MaxModRevision' = c.maxModRevision ∧ v4.MinCreateRevision' = c.minCreateRevision ∧ v4.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v4, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f4 = 0 by assumption)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f4 = 0 by assumption)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f4 = 0 by assumption)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f4 = 0 by assumption)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `SortOrder`
  all_goals
    wp_join iprop(∃ v5 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v5 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v5.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v5.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v5.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v5.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v5.Limit' = (if f3 = 0 then c.limit else f3) ∧ v5.Revision' = (if f4 = 0 then c.revision else f4) ∧ v5.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v5.SortTarget' = c.sortTarget ∧ v5.Serializable' = c.serializable ∧ v5.KeysOnly' = c.keysOnly ∧ v5.CountOnly' = c.countOnly ∧ v5.MinModRevision' = c.minModRevision ∧ v5.MaxModRevision' = c.maxModRevision ∧ v5.MinCreateRevision' = c.minCreateRevision ∧ v5.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v5, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f5 = 0 by assumption)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f5 = 0 by assumption)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f5 = 0 by assumption)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (if_neg (show ¬ f5 = 0 by assumption)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, (Hv.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `SortTarget`
  all_goals
    wp_join iprop(∃ v6 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v6 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v6.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v6.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v6.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v6.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v6.Limit' = (if f3 = 0 then c.limit else f3) ∧ v6.Revision' = (if f4 = 0 then c.revision else f4) ∧ v6.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v6.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v6.Serializable' = c.serializable ∧ v6.KeysOnly' = c.keysOnly ∧ v6.CountOnly' = c.countOnly ∧ v6.MinModRevision' = c.minModRevision ∧ v6.MaxModRevision' = c.maxModRevision ∧ v6.MinCreateRevision' = c.minCreateRevision ∧ v6.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v6, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f6 = 0 by assumption)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f6 = 0 by assumption)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f6 = 0 by assumption)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f6 = 0 by assumption)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `Serializable`
  all_goals
    wp_join iprop(∃ v7 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v7 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v7.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v7.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v7.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v7.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v7.Limit' = (if f3 = 0 then c.limit else f3) ∧ v7.Revision' = (if f4 = 0 then c.revision else f4) ∧ v7.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v7.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v7.Serializable' = (f7 || c.serializable) ∧ v7.KeysOnly' = c.keysOnly ∧ v7.CountOnly' = c.countOnly ∧ v7.MinModRevision' = c.minModRevision ∧ v7.MaxModRevision' = c.maxModRevision ∧ v7.MinCreateRevision' = c.minCreateRevision ∧ v7.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v7, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `KeysOnly`
  all_goals
    wp_join iprop(∃ v8 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v8 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v8.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v8.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v8.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v8.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v8.Limit' = (if f3 = 0 then c.limit else f3) ∧ v8.Revision' = (if f4 = 0 then c.revision else f4) ∧ v8.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v8.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v8.Serializable' = (f7 || c.serializable) ∧ v8.KeysOnly' = (f8 || c.keysOnly) ∧ v8.CountOnly' = c.countOnly ∧ v8.MinModRevision' = c.minModRevision ∧ v8.MaxModRevision' = c.maxModRevision ∧ v8.MinCreateRevision' = c.minCreateRevision ∧ v8.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v8, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `CountOnly`
  all_goals
    wp_join iprop(∃ v9 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v9 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v9.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v9.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v9.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v9.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v9.Limit' = (if f3 = 0 then c.limit else f3) ∧ v9.Revision' = (if f4 = 0 then c.revision else f4) ∧ v9.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v9.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v9.Serializable' = (f7 || c.serializable) ∧ v9.KeysOnly' = (f8 || c.keysOnly) ∧ v9.CountOnly' = (f9 || c.countOnly) ∧ v9.MinModRevision' = c.minModRevision ∧ v9.MaxModRevision' = c.maxModRevision ∧ v9.MinCreateRevision' = c.minCreateRevision ∧ v9.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v9, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, rfl, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `MinModRevision`
  all_goals
    wp_join iprop(∃ v10 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v10 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v10.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v10.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v10.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v10.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v10.Limit' = (if f3 = 0 then c.limit else f3) ∧ v10.Revision' = (if f4 = 0 then c.revision else f4) ∧ v10.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v10.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v10.Serializable' = (f7 || c.serializable) ∧ v10.KeysOnly' = (f8 || c.keysOnly) ∧ v10.CountOnly' = (f9 || c.countOnly) ∧ v10.MinModRevision' = (if f10 = 0 then c.minModRevision else f10) ∧ v10.MaxModRevision' = c.maxModRevision ∧ v10.MinCreateRevision' = c.minCreateRevision ∧ v10.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v10, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (if_neg (show ¬ f10 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (if_neg (show ¬ f10 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (if_neg (show ¬ f10 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (if_neg (show ¬ f10 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `MaxModRevision`
  all_goals
    wp_join iprop(∃ v11 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v11 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v11.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v11.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v11.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v11.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v11.Limit' = (if f3 = 0 then c.limit else f3) ∧ v11.Revision' = (if f4 = 0 then c.revision else f4) ∧ v11.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v11.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v11.Serializable' = (f7 || c.serializable) ∧ v11.KeysOnly' = (f8 || c.keysOnly) ∧ v11.CountOnly' = (f9 || c.countOnly) ∧ v11.MinModRevision' = (if f10 = 0 then c.minModRevision else f10) ∧ v11.MaxModRevision' = (if f11 = 0 then c.maxModRevision else f11) ∧ v11.MinCreateRevision' = c.minCreateRevision ∧ v11.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v11, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (if_neg (show ¬ f11 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (if_neg (show ¬ f11 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (if_neg (show ¬ f11 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (if_neg (show ¬ f11 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `MinCreateRevision`
  all_goals
    wp_join iprop(∃ v12 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v12 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v12.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v12.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v12.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v12.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v12.Limit' = (if f3 = 0 then c.limit else f3) ∧ v12.Revision' = (if f4 = 0 then c.revision else f4) ∧ v12.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v12.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v12.Serializable' = (f7 || c.serializable) ∧ v12.KeysOnly' = (f8 || c.keysOnly) ∧ v12.CountOnly' = (f9 || c.countOnly) ∧ v12.MinModRevision' = (if f10 = 0 then c.minModRevision else f10) ∧ v12.MaxModRevision' = (if f11 = 0 then c.maxModRevision else f11) ∧ v12.MinCreateRevision' = (if f12 = 0 then c.minCreateRevision else f12) ∧ v12.MaxCreateRevision' = c.maxCreateRevision⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v12, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f12 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f12 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f12 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f12 = 0 by assumption)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2.2.2.2.2.2.2⟩)
                done)))
  -- `MaxCreateRevision`
  all_goals
    wp_join iprop(∃ v13 : etcdserverpb.RangeRequest, "Hl" ∷ l ↦ v13 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ bytesNilOwn v13.Key' (if f1 = [] then c.key else f1) ∗ "HB2" ∷ bytesNilOwn v13.RangeEnd' (if f2 = [] then c.rangeEnd else f2) ∗
        "Hu" ∷ v13.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v13.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v13.Limit' = (if f3 = 0 then c.limit else f3) ∧ v13.Revision' = (if f4 = 0 then c.revision else f4) ∧ v13.SortOrder' = (if f5 = 0 then c.sortOrder else f5) ∧ v13.SortTarget' = (if f6 = 0 then c.sortTarget else f6) ∧ v13.Serializable' = (f7 || c.serializable) ∧ v13.KeysOnly' = (f8 || c.keysOnly) ∧ v13.CountOnly' = (f9 || c.countOnly) ∧ v13.MinModRevision' = (if f10 = 0 then c.minModRevision else f10) ∧ v13.MaxModRevision' = (if f11 = 0 then c.maxModRevision else f11) ∧ v13.MinCreateRevision' = (if f12 = 0 then c.minCreateRevision else f12) ∧ v13.MaxCreateRevision' = (if f13 = 0 then c.maxCreateRevision else f13)⌝)
      with [Hl m src HB1 HB2 Hu Hucap] as ⟨%v13, Hl, m, src, HB1, HB2, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f13 = 0 by assumption)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f13 = 0 by assumption)).symm⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.2).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.2).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f13 = 0 by assumption)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (if_neg (show ¬ f13 = 0 by assumption)).symm⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.2).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, Hv.2.2.2.2.2.1, Hv.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.1, Hv.2.2.2.2.2.2.2.2.2.1, (Hv.2.2.2.2.2.2.2.2.2.2).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm⟩)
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
    unfold rangeReqDecSt
    iexists _
    iframe Hl
    simp only [rangeReqMergeC, List.append_nil]
    iframe
    try (ipureintro; exact Hv)

end proof

end EtcdGrove
end Perennial
