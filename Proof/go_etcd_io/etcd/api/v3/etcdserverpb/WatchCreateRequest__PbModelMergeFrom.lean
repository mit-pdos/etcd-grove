/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/WatchCreateRequest__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`; a non-nil `filters` appended to the destination's,
`append`), then `src`'s unknown fields appended; `watchCreateReqMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.WatchCreateRequest__PbModelMergeFrom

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

/-- A nil slice holds the empty list. -/
theorem wcr_nil_ownSlice_empty {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (dq : DFrac)
    (xs : List V) : (slice.nil ↦*{dq} xs : IProp GF) ⊢ ⌜xs = []⌝ := by
  iintro H
  ihave %Hl := ownSlice_len _ _ _ $$ H
  ipureintro
  apply List.eq_nil_of_length_eq_zero
  rw [Hl.1]; rfl

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem WatchCreateRequest.PbModelMergeFrom.wp_proof :
    WatchCreateRequest.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold watchCreateReqDecSt at Hst
  icases Hst with ⟨%v, Hl, HB1, HB2, HB3, HB3c, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold watchCreateReqDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold watchCreateReqRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold watchCreateReqCells at Hc
  icases Hc with ⟨%s1, %s2, %s3, #Hf, #HS1, #HS2, #HS3⟩
  iunfold watchCreateReqFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5, #HF6, #HF7, #HF8⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %HSl1 := ownSlice_len _ _ _ $$ HS1
  ihave %HSl2 := ownSlice_len _ _ _ $$ HS2
  ihave %HSl3 := ownSlice_len _ _ _ $$ HS3
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨f1, f2, f3, f4, f5, f6, f7, f8, u⟩
  simp only at HSl1 HSl2 HSl3 Hul Huf ⊢
  -- the fields: each `if` joined into the struct merged so far
  -- `Key`
  all_goals
    wp_join iprop(∃ v1 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v1.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v1.RangeEnd' ↦* c.rangeEnd ∗
        "HB3" ∷ v1.Filters' ↦* c.filters ∗ "HB3c" ∷ ownSliceCap w32 v1.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v1.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v1.StartRevision' = c.startRevision ∧ v1.ProgressNotify' = c.progressNotify ∧ v1.PrevKv' = c.prevKv ∧ v1.WatchId' = c.watchId ∧ v1.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v1, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p1 %Hp1 ⟨Hsl1, Hslc1⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl1 $Hslc1 $HS1] as %d1 ⟨HB1', -, -⟩
           iclear HB1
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
    wp_join iprop(∃ v2 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v2 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v2.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v2.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v2.Filters' ↦* c.filters ∗ "HB3c" ∷ ownSliceCap w32 v2.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v2.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v2.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v2.StartRevision' = c.startRevision ∧ v2.ProgressNotify' = c.progressNotify ∧ v2.PrevKv' = c.prevKv ∧ v2.WatchId' = c.watchId ∧ v2.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v2, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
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
  -- `StartRevision`
  all_goals
    wp_join iprop(∃ v3 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v3 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v3.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v3.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v3.Filters' ↦* c.filters ∗ "HB3c" ∷ ownSliceCap w32 v3.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v3.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v3.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v3.StartRevision' = (if f3 = 0 then c.startRevision else f3) ∧ v3.ProgressNotify' = c.progressNotify ∧ v3.PrevKv' = c.prevKv ∧ v3.WatchId' = c.watchId ∧ v3.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v3, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f3 = 0 by assumption)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hv.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
  -- `ProgressNotify`
  all_goals
    wp_join iprop(∃ v4 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v4 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v4.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v4.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v4.Filters' ↦* c.filters ∗ "HB3c" ∷ ownSliceCap w32 v4.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v4.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v4.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v4.StartRevision' = (if f3 = 0 then c.startRevision else f3) ∧ v4.ProgressNotify' = (f4 || c.progressNotify) ∧ v4.PrevKv' = c.prevKv ∧ v4.WatchId' = c.watchId ∧ v4.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v4, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, rfl, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, rfl, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, rfl, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, rfl, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
  -- `Filters`: appended to (`append`, the destination's list owned with its capacity) if the source's is non-nil
  all_goals
    wp_join iprop(∃ v5 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v5 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v5.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v5.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v5.Filters' ↦* (c.filters ++ f5) ∗ "HB3c" ∷ ownSliceCap w32 v5.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v5.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v5.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v5.StartRevision' = (if f3 = 0 then c.startRevision else f3) ∧ v5.ProgressNotify' = (f4 || c.progressNotify) ∧ v5.PrevKv' = c.prevKv ∧ v5.WatchId' = c.watchId ∧ v5.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v5, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (ihave %h5 := wcr_nil_ownSlice_empty _ _ $$ HS3
           subst h5
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [List.append_nil]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [List.append_nil]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           wp_apply wp_slice_append $$ [$HB3 $HB3c $HS3] as %d3 ⟨HB3, HB3c, -⟩
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
    · first
        | (ihave %h5 := wcr_nil_ownSlice_empty _ _ $$ HS3
           subst h5
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [List.append_nil]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [List.append_nil]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           wp_apply wp_slice_append $$ [$HB3 $HB3c $HS3] as %d3 ⟨HB3, HB3c, -⟩
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
  -- `PrevKv`
  all_goals
    wp_join iprop(∃ v6 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v6 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v6.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v6.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v6.Filters' ↦* (c.filters ++ f5) ∗ "HB3c" ∷ ownSliceCap w32 v6.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v6.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v6.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v6.StartRevision' = (if f3 = 0 then c.startRevision else f3) ∧ v6.ProgressNotify' = (f4 || c.progressNotify) ∧ v6.PrevKv' = (f6 || c.prevKv) ∧ v6.WatchId' = c.watchId ∧ v6.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v6, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, rfl, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, rfl, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, rfl, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, rfl, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
  -- `WatchId`
  all_goals
    wp_join iprop(∃ v7 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v7 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v7.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v7.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v7.Filters' ↦* (c.filters ++ f5) ∗ "HB3c" ∷ ownSliceCap w32 v7.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v7.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v7.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v7.StartRevision' = (if f3 = 0 then c.startRevision else f3) ∧ v7.ProgressNotify' = (f4 || c.progressNotify) ∧ v7.PrevKv' = (f6 || c.prevKv) ∧ v7.WatchId' = (if f7 = 0 then c.watchId else f7) ∧ v7.Fragment' = c.fragment⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v7, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f7 = 0 by assumption)).symm, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f7 = 0 by assumption)).symm, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f7 = 0 by assumption)).symm, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (if_neg (show ¬ f7 = 0 by assumption)).symm, Hv.2.2.2.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, (Hv.2.2.2.1).trans (if_pos (show (W64 0 : w64) = 0 from rfl)).symm, Hv.2.2.2.2⟩)
                done)))
  -- `Fragment`
  all_goals
    wp_join iprop(∃ v8 : etcdserverpb.WatchCreateRequest, "Hl" ∷ l ↦ v8 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB1" ∷ v8.Key' ↦* (if f1 = [] then c.key else f1) ∗ "HB2" ∷ v8.RangeEnd' ↦* (if f2 = [] then c.rangeEnd else f2) ∗
        "HB3" ∷ v8.Filters' ↦* (c.filters ++ f5) ∗ "HB3c" ∷ ownSliceCap w32 v8.Filters' (DFrac.own 1) ∗
        "Hu" ∷ v8.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v8.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v8.StartRevision' = (if f3 = 0 then c.startRevision else f3) ∧ v8.ProgressNotify' = (f4 || c.progressNotify) ∧ v8.PrevKv' = (f6 || c.prevKv) ∧ v8.WatchId' = (if f7 = 0 then c.watchId else f7) ∧ v8.Fragment' = (f8 || c.fragment)⌝)
      with [Hl m src HB1 HB2 HB3 HB3c Hu Hucap] as ⟨%v8, Hl, m, src, HB1, HB2, HB3, HB3c, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, rfl⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2⟩)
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
    unfold watchCreateReqDecSt
    iexists _
    iframe Hl
    simp only [watchCreateReqMergeC, List.append_nil]
    iframe
    try (ipureintro; exact Hv)

end proof

end EtcdGrove
end Perennial
