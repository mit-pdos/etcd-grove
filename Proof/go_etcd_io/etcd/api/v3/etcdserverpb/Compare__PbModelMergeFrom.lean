/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Compare__PbModelMergeFrom.lean`: each non-zero field of the frozen `src` stored
(a `bytes` field as `append([]byte{}, …)`), then `src`'s oneof member if set (into `m`'s wrapper if it
holds the same member, else into a new one), then `src`'s unknown fields appended; `cmpMergeC`.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Compare__PbModelMergeFrom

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
theorem Compare.PbModelMergeFrom.wp_proof :
    Compare.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold cmpDecSt at Hst
  icases Hst with ⟨%v, Hl, HB3, HB4, %Hs, HT, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | #Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold cmpDecSt
    iexists v
    iframe
    ipureintro; exact Hs
  iunfold cmpRoC at Hro
  icases Hro with ⟨%Hsnn, #Hc, #Hpb, %Huf⟩
  iunfold cmpCells at Hc
  icases Hc with ⟨%s3, %s4, %iv, #Hf, #HS3, #HS4, #HTs⟩
  iunfold cmpFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %HSl3 := ownSlice_len _ _ _ $$ HS3
  ihave %HSl4 := ownSlice_len _ _ _ $$ HS4
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨f1, f2, f3, f4, f5, u⟩
  simp only at HSl3 HSl4 Hul Huf ⊢
  -- the fields: each `if` joined into the struct merged so far
  -- `Result`
  all_goals
    wp_join iprop(∃ v1 : etcdserverpb.Compare, "Hl" ∷ l ↦ v1 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB3" ∷ bytesNilOwn v1.Key' c.key ∗ "HB4" ∷ bytesNilOwn v1.RangeEnd' c.rangeEnd ∗
        "HT" ∷ cmpTUAt v1.TargetUnion' (DFrac.own 1) (DFrac.own 1) c.targetUnion ∗
        "Hu" ∷ v1.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v1.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v1.Result' = (if f1 = 0 then c.result else f1) ∧ v1.Target' = c.target⌝)
      with [Hl m src HB3 HB4 HT Hu Hucap] as ⟨%v1, Hl, m, src, HB3, HB4, HT, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(if_neg (show ¬ f1 = 0 by assumption)).symm, Hs.2⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨(Hs.1).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm, Hs.2⟩)
                done)))
  -- `Target`
  all_goals
    wp_join iprop(∃ v2 : etcdserverpb.Compare, "Hl" ∷ l ↦ v2 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB3" ∷ bytesNilOwn v2.Key' c.key ∗ "HB4" ∷ bytesNilOwn v2.RangeEnd' c.rangeEnd ∗
        "HT" ∷ cmpTUAt v2.TargetUnion' (DFrac.own 1) (DFrac.own 1) c.targetUnion ∗
        "Hu" ∷ v2.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v2.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v2.Result' = (if f1 = 0 then c.result else f1) ∧ v2.Target' = (if f2 = 0 then c.target else f2)⌝)
      with [Hl m src HB3 HB4 HT Hu Hucap] as ⟨%v2, Hl, m, src, HB3, HB4, HT, Hu, Hucap, %Hv⟩
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)))
    · first
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (if_neg (show ¬ f2 = 0 by assumption)).symm⟩)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                iframe
                try iframe
                try (ipureintro; exact ⟨Hv.1, (Hv.2).trans (if_pos (show (W32 0 : w32) = 0 from rfl)).symm⟩)
                done)))
  -- `Key`
  all_goals
    wp_join iprop(∃ v3 : etcdserverpb.Compare, "Hl" ∷ l ↦ v3 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB3" ∷ bytesNilOwn v3.Key' (if f3 = [] then c.key else f3) ∗ "HB4" ∷ bytesNilOwn v3.RangeEnd' c.rangeEnd ∗
        "HT" ∷ cmpTUAt v3.TargetUnion' (DFrac.own 1) (DFrac.own 1) c.targetUnion ∗
        "Hu" ∷ v3.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v3.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v3.Result' = (if f1 = 0 then c.result else f1) ∧ v3.Target' = (if f2 = 0 then c.target else f2)⌝)
      with [Hl m src HB3 HB4 HT Hu Hucap] as ⟨%v3, Hl, m, src, HB3, HB4, HT, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p3 %Hp3 ⟨Hsl3, Hslc3⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl3 $Hslc3 $HS3] as %d3 ⟨HB3', -, -⟩
           iclear HB3
           ihave HB3' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f3 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl3; word) $$ HB3'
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
           ihave HB3' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f3 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl3; word) $$ HB3'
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
  -- `RangeEnd`
  all_goals
    wp_join iprop(∃ v4 : etcdserverpb.Compare, "Hl" ∷ l ↦ v4 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB3" ∷ bytesNilOwn v4.Key' (if f3 = [] then c.key else f3) ∗ "HB4" ∷ bytesNilOwn v4.RangeEnd' (if f4 = [] then c.rangeEnd else f4) ∗
        "HT" ∷ cmpTUAt v4.TargetUnion' (DFrac.own 1) (DFrac.own 1) c.targetUnion ∗
        "Hu" ∷ v4.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v4.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v4.Result' = (if f1 = 0 then c.result else f1) ∧ v4.Target' = (if f2 = 0 then c.target else f2)⌝)
      with [Hl m src HB3 HB4 HT Hu Hucap] as ⟨%v4, Hl, m, src, HB3, HB4, HT, Hu, Hucap, %Hv⟩
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p4 %Hp4 ⟨Hsl4, Hslc4⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl4 $Hslc4 $HS4] as %d4 ⟨HB4', -, -⟩
           iclear HB4
           ihave HB4' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f4 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl4; word) $$ HB4'
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HSl4; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HSl4; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
    · first
        | (wp_apply (wp_slice_literal_nonnull (V := w8) [])
           isplitr
           · ipureintro; rfl
           iintro %p4 %Hp4 ⟨Hsl4, Hslc4⟩
           wp_auto
           wp_apply wp_slice_append $$ [$Hsl4 $Hslc4 $HS4] as %d4 ⟨HB4', -, -⟩
           iclear HB4
           ihave HB4' := bytesNilOwn_of_ne (GF := GF) _ _ (show ([] : List w8) ++ f4 ≠ [] by rw [List.nil_append]; intro h; subst h; simp at HSl4; word) $$ HB4'
           try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HSl4; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_neg (show ¬ f4 = [] by intro h; subst h; simp at HSl4; word)]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
        | (try wp_auto
           first | wp_join_done | skip
           (first
             | (iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)
             | (isplitr
                · ipureintro; rfl
                iexists _
                rw [if_pos (show f4 = [] from List.eq_nil_of_length_eq_zero (by word))]
                iframe
                try iframe
                try (ipureintro; exact Hv)
                done)))
  -- `TargetUnion`: the type switch on `src`'s member, then on `m`'s
  all_goals
    wp_join iprop(∃ v5 : etcdserverpb.Compare, "Hl" ∷ l ↦ v5 ∗ "m" ∷ m_ptr ↦ l ∗ "src" ∷ src_ptr ↦ src ∗
        "HB3" ∷ bytesNilOwn v5.Key' (if f3 = [] then c.key else f3) ∗ "HB4" ∷ bytesNilOwn v5.RangeEnd' (if f4 = [] then c.rangeEnd else f4) ∗
        "HT" ∷ cmpTUAt v5.TargetUnion' (DFrac.own 1) (DFrac.own 1) (f5.or c.targetUnion) ∗
        "Hu" ∷ v5.unknownFields' ↦* c.uf ∗ "Hucap" ∷ ownSliceCap w8 v5.unknownFields' (DFrac.own 1) ∗
        "%Hv" ∷ ⌜v5.Result' = (if f1 = 0 then c.result else f1) ∧ v5.Target' = (if f2 = 0 then c.target else f2)⌝) at next
      with [Hl m src HB3 HB4 HT Hu Hucap] as ⟨%v5, Hl, m, src, HB3, HB4, HT, Hu, Hucap, %Hv⟩
    rcases f5 with _ | (w5 | w5 | w5 | b5 | w5)
    · iunfold cmpTUAt at HTs
      icases HTs with %hivs
      subst hivs
      wp_auto
      first | wp_join_done | skip
      iexists _
      iframe Hl
      try simp only [Option.or]
      iframe
      ipureintro; exact Hv
    · iunfold cmpTUAt at HTs
      icases HTs with ⟨%p, %hivs, #HVs⟩
      rcases hivs with ⟨hivs, hp⟩
      subst hivs
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
      · ihave %hivd := cmpTUAt_none_elim _ _ _ $$ HT
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_version_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        simp only [decide_eq_false hq]
        wp_auto
        ihave HT := cmpTUAt_version_field _ _ (DFrac.own 1) hq $$ HV
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_createRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_modRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %sq, %hivd, HV, HVB⟩ := cmpTUAt_value_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_lease_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_version_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
    · iunfold cmpTUAt at HTs
      icases HTs with ⟨%p, %hivs, #HVs⟩
      rcases hivs with ⟨hivs, hp⟩
      subst hivs
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
      · ihave %hivd := cmpTUAt_none_elim _ _ _ $$ HT
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_version_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_createRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        simp only [decide_eq_false hq]
        wp_auto
        ihave HT := cmpTUAt_createRevision_field _ _ (DFrac.own 1) hq $$ HV
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_modRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %sq, %hivd, HV, HVB⟩ := cmpTUAt_value_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_lease_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_createRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
    · iunfold cmpTUAt at HTs
      icases HTs with ⟨%p, %hivs, #HVs⟩
      rcases hivs with ⟨hivs, hp⟩
      subst hivs
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
      · ihave %hivd := cmpTUAt_none_elim _ _ _ $$ HT
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_version_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_createRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_modRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        simp only [decide_eq_false hq]
        wp_auto
        ihave HT := cmpTUAt_modRevision_field _ _ (DFrac.own 1) hq $$ HV
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %sq, %hivd, HV, HVB⟩ := cmpTUAt_value_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_lease_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_modRevision_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
    · iunfold cmpTUAt at HTs
      icases HTs with ⟨%p, %sp, %hivs, #HVs, #HVBs⟩
      rcases hivs with ⟨hivs, hp⟩
      subst hivs
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
      · ihave %hivd := cmpTUAt_none_elim _ _ _ $$ HT
        rw [hivd]
        wp_auto
        wp_apply (wp_slice_literal_nonnull (V := w8) [])
        isplitr
        · ipureintro; rfl
        iintro %pv %Hpv ⟨Hsl5, Hslc5⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hsl5 $Hslc5 $HVBs] as %d5 ⟨HB5, -, -⟩
        try wp_auto
        try simp only [List.nil_append]
        ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» HB5
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_version_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        wp_apply (wp_slice_literal_nonnull (V := w8) [])
        isplitr
        · ipureintro; rfl
        iintro %pv %Hpv ⟨Hsl5, Hslc5⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hsl5 $Hslc5 $HVBs] as %d5 ⟨HB5, -, -⟩
        try wp_auto
        try simp only [List.nil_append]
        ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» HB5
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_createRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        wp_apply (wp_slice_literal_nonnull (V := w8) [])
        isplitr
        · ipureintro; rfl
        iintro %pv %Hpv ⟨Hsl5, Hslc5⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hsl5 $Hslc5 $HVBs] as %d5 ⟨HB5, -, -⟩
        try wp_auto
        try simp only [List.nil_append]
        ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» HB5
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_modRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        wp_apply (wp_slice_literal_nonnull (V := w8) [])
        isplitr
        · ipureintro; rfl
        iintro %pv %Hpv ⟨Hsl5, Hslc5⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hsl5 $Hslc5 $HVBs] as %d5 ⟨HB5, -, -⟩
        try wp_auto
        try simp only [List.nil_append]
        ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» HB5
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %sq, %hivd, HV, HVB⟩ := cmpTUAt_value_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        simp only [decide_eq_false hq]
        wp_auto
        wp_apply (wp_slice_literal_nonnull (V := w8) [])
        isplitr
        · ipureintro; rfl
        iintro %pv %Hpv ⟨Hsl5, Hslc5⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hsl5 $Hslc5 $HVBs] as %d5 ⟨HB5, -, -⟩
        try wp_auto
        try simp only [List.nil_append]
        ihave HT := cmpTUAt_value_field _ _ _ hq $$ HV HB5
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_lease_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        wp_apply (wp_slice_literal_nonnull (V := w8) [])
        isplitr
        · ipureintro; rfl
        iintro %pv %Hpv ⟨Hsl5, Hslc5⟩
        wp_auto
        wp_apply wp_slice_append $$ [$Hsl5 $Hslc5 $HVBs] as %d5 ⟨HB5, -, -⟩
        try wp_auto
        try simp only [List.nil_append]
        ihave HT := cmpTUAt_value_intro _ _ _ $$ «$r0» HB5
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
    · iunfold cmpTUAt at HTs
      icases HTs with ⟨%p, %hivs, #HVs⟩
      rcases hivs with ⟨hivs, hp⟩
      subst hivs
      wp_auto
      simp only [decide_eq_false hp]
      wp_auto
      rcases htu : c.targetUnion with _ | (w | w | w | bs' | w)
      · ihave %hivd := cmpTUAt_none_elim _ _ _ $$ HT
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_version_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_createRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_modRevision_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %sq, %hivd, HV, HVB⟩ := cmpTUAt_value_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        ihave HT := cmpTUAt_lease_intro _ _ (DFrac.own 1) $$ «$r0»
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
      · ihave ⟨%q, %hivd, HV⟩ := cmpTUAt_lease_elim _ _ _ _ $$ HT
        rcases hivd with ⟨hivd, hq⟩
        rw [hivd]
        wp_auto
        simp only [decide_eq_false hq]
        wp_auto
        ihave HT := cmpTUAt_lease_field _ _ (DFrac.own 1) hq $$ HV
        first | wp_join_done | skip
        iexists _
        iframe Hl
        try simp only [Option.or]
        try simp only [hivd]
        try simp only
        iframe
        ipureintro; exact Hv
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
    unfold cmpDecSt
    iexists _
    iframe Hl
    simp only [cmpMergeC, List.append_nil]
    iframe
    try (ipureintro; exact Hv)

end proof

end EtcdGrove
end Perennial
