/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChange__PbModelMergeFrom.lean`: a nil source returns at
once; otherwise each field set in the source is copied into a fresh cell (`Context` into a fresh non-nil slice), and a non-empty source's unknown
fields (frozen beside its invariant) are appended to the destination's: `cc1MergeC`. As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChange__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

theorem raftpb.ConfChange.PbModelMergeFrom.wp_proof :
    raftpb.ConfChange.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src dq cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold cc1DecSt at Hst
  icases Hst with ⟨%v, Hl, Hi, Ht, Hn, Hd, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hm)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    isplitl
    · unfold cc1DecSt
      iexists v
      iframe
    · ileft; ipureintro; trivial
  iunfold cc1PtsC at Hm
  icases Hm with ⟨%pi, %pt, %pn, %csl, %Hsnn, HI, #HIc, HT, #HTc, HN, #HNc, HC, #HCc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨id, type, nodeId, context, u⟩
  simp only at Huf ⊢
  -- `Id`
  all_goals cases id
  all_goals ihave #HIc' := HIc
  all_goals (iunfold optCell at HIc'; try simp only)
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto)
  -- `Type`
  all_goals cases type
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- `NodeId`
  all_goals cases nodeId
  all_goals ihave #HNc' := HNc
  all_goals (iunfold optCell at HNc'; try simp only)
  all_goals first
    | (icases HNc' with %Hpn; subst Hpn; wp_auto)
    | (ihave %Hpn := typedPointsto_not_null pn _ _ $$ HNc'
       simp only [decide_eq_false Hpn, Bool.not_false]
       wp_auto)
  -- `Context`
  all_goals cases context
  all_goals ihave #HCc' := HCc
  all_goals (iunfold bytesC at HCc'; try simp only)
  all_goals first
    | (icases HCc' with %Hcs; subst Hcs; wp_auto)
    | (icases HCc' with ⟨%Hcs, #Hcsb⟩
       simp only [decide_eq_false Hcs, Bool.not_false]
       wp_auto
       wp_apply (wp_slice_literal_nonnull (V := w8) [])
       isplitr
       · ipureintro; rfl
       iintro %p %Hp ⟨Hsl, Hslc⟩
       wp_auto
       rename_i bs
       ihave %Hdl := ownSlice_len _ _ _ $$ Hcsb
       rcases Classical.em (bs = []) with hb | hb
       all_goals first
         | (subst hb
            have hdl0 : csl.len = W64 0 := by simp at Hdl; word
            have hsz : (W64 (go.arrayLiteralSize ([] : List keyed_element)) : w64) = W64 0 := rfl
            rw [hsz] at *
            wp_bind
            iapply (wp_slice_append_fits (V := w8) (slice.mk p (W64 0) (W64 0)) csl _
              ⟨show 0 ≤ sint.Z (W64 0) by decide, by rw [hdl0]; decide⟩
              (by rw [hdl0]; show sint.Z (W64 0) + sint.Z (W64 0) ≤ sint.Z (W64 0); decide))
            wp_apply (wp_slice_copy_of_len_zero (V := w8) _ csl hdl0)
            isplitr
            · ipureintro; exact isPanic_intoVal _
            imodintro
            wp_auto
            rw [hdl0]
            have hptr : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).ptr = p := by
              simp only [slice.slice, sliceIndexRef]
              rw [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
            have hSl : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).len = W64 0 := by
              simp only [slice.slice]; decide
            have hSc : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0)).cap = W64 0 := by
              simp only [slice.slice]; decide
            have hdnn : slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ≠ slice.nil := by
              intro e; apply Hp; rw [← hptr, e]; rfl
            ihave Hd' : (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0) ↦* ([] : List w8))
              $$ []
            · iapply ownSlice_empty (V := w8) (DFrac.own 1) _ (by rw [hSl]; rfl) (by rw [hSc]; decide)
              rw [hptr]
              iapply array_empty _ _ Hp
            ihave Hdcap : ownSliceCap w8 (slice.slice (slice.mk p (W64 0) (W64 0)) w8 (W64 0) (W64 0 + W64 0))
              (DFrac.own 1) $$ []
            · iapply ownSliceCap_empty (V := w8) _ (by rw [hSl, hSc]) (by rw [hSl]; decide))
         | (wp_apply wp_slice_append $$ [$Hsl $Hslc $Hcsb] as %d' ⟨Hd', Hdcap, -⟩
            ihave %Hdl' := ownSlice_len _ _ _ $$ Hd'
            have hdnn : d' ≠ slice.nil := by
              intro e; apply hb
              apply List.eq_nil_of_length_eq_zero
              have h1 := Hdl'.1
              rw [e, List.nil_append] at h1
              rw [h1]; rfl))
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged change, the source given back
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    isplitr [HI HT HN HC]
    · unfold cc1DecSt
      iexists _
      iframe Hl
      simp only [cc1MergeC, Option.some_or, Option.none_or, PbDec.cellOwn, PbDec.bytesOwn,
        List.append_nil]
      all_goals (try iframe)
      all_goals (try (ipureintro; assumption))
    · iright
      iapply (cc1PtsC_fold src dq ⟨_, _, _, _, _⟩ _ _ _ _ Hsnn) $$ HI HIc HT HTc HN HNc HC HCc Hpb

end proof

end EtcdGrove
end Perennial
