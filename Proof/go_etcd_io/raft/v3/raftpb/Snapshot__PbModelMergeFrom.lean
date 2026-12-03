/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Snapshot__PbModelMergeFrom.lean`: a nil source returns at
once; otherwise a set `Data` is copied into a fresh non-nil slice, a set `Metadata` is merged into the
destination's (a fresh `SnapshotMetadata{}` if nil, `smDecSt_zero`) by `SnapshotMetadata.PbModelMergeFrom`,
and a non-empty source's unknown fields appended: `snapMergeC`. As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__PbModelMergeFrom
public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelMergeFrom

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

set_option maxHeartbeats 1000000 in
theorem raftpb.Snapshot.PbModelMergeFrom.wp_proof
    (wp_smMerge : raftpb.SnapshotMetadata.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.Snapshot.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src dq cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold snapDecSt at Hst
  icases Hst with ⟨%v, Hl, Hdd, Hdc, Hu, Hucap⟩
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
    · unfold snapDecSt
      iexists v
      iframe
    · ileft; ipureintro; trivial
  iunfold ownSnapCC at Hm
  icases Hm with ⟨%ds, %pc, %Hsnn, HD, HDc, HC, Hc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨data, confState, u⟩
  rcases c with ⟨cd, cconf, cu⟩
  simp only at Huf ⊢
  -- `Data`
  all_goals cases data
  all_goals (iunfold bytesCC at HDc; try simp only)
  all_goals first
    | (icases HDc with %Hds; subst Hds; wp_auto)
    | (icases HDc with ⟨%Hds, Hdsb⟩
       simp only [decide_eq_false Hds, Bool.not_false]
       wp_auto
       wp_apply (wp_slice_literal_nonnull (V := w8) [])
       isplitr
       · ipureintro; rfl
       iintro %p %Hp ⟨Hsl, Hslc⟩
       wp_auto
       rename_i bs
       ihave %Hdl := ownSlice_len _ _ _ $$ Hdsb
       rcases Classical.em (bs = []) with hb | hb
       all_goals first
         | (subst hb
            have hdl0 : ds.len = W64 0 := by simp at Hdl; word
            have hsz : (W64 (go.arrayLiteralSize ([] : List keyed_element)) : w64) = W64 0 := rfl
            rw [hsz] at *
            wp_bind
            iapply (wp_slice_append_fits (V := w8) (slice.mk p (W64 0) (W64 0)) ds _
              ⟨show 0 ≤ sint.Z (W64 0) by decide, by rw [hdl0]; decide⟩
              (by rw [hdl0]; show sint.Z (W64 0) + sint.Z (W64 0) ≤ sint.Z (W64 0); decide))
            wp_apply (wp_slice_copy_of_len_zero (V := w8) _ ds hdl0)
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
         | (wp_apply wp_slice_append $$ [$Hsl $Hslc $Hdsb] as %d' ⟨Hd', Hdcap, Hdsb⟩
            ihave %Hdl' := ownSlice_len _ _ _ $$ Hd'
            have hdnn : d' ≠ slice.nil := by
              intro e; apply hb
              apply List.eq_nil_of_length_eq_zero
              have h1 := Hdl'.1
              rw [e, List.nil_append] at h1
              rw [h1]; rfl))
  all_goals first
    | (ihave HDc : bytesCC (GF := GF) ds dq (some _) $$ [Hdsb]
       · simp only [bytesCC]; iframe; ipureintro; exact Hds)
    | (ihave HDc : bytesCC (GF := GF) slice.nil dq none $$ []
       · simp only [bytesCC]; ipureintro; trivial)
  -- `Metadata`: merged into the destination's (allocated if nil)
  all_goals rcases confState with _ | ccs
  all_goals iunfold smOptCC at Hc
  all_goals first
    | (icases Hc with %Hpc
       subst Hpc
       wp_auto
       ihave Hco : smOptCC (GF := GF) null dq none $$ []
       · simp only [smOptCC]; ipureintro; trivial)
    | (ihave %Hpc : ⌜pc ≠ null⌝ $$ [Hc]
       · iapply smPtsCC_ne_null $$ Hc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       rcases cconf with _ | cc0
       all_goals simp only [smDecOpt]
       all_goals first
         | (icases Hdc with %Hdc
            rw [Hdc]
            wp_auto
            ihave Hcs := smDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
            simp only
            wp_apply +noauto (wp_smMerge «$r0_ptr» smEmpty pc _ ccs) $$ [Hcs Hc] as ⟨Hcs, Hc⟩
            · iframe)
         | (ihave %Hdcn := smDecSt_ne_null _ _ $$ Hdc
            simp only [decide_eq_false Hdcn]
            wp_auto
            wp_apply +noauto (wp_smMerge _ _ pc _ ccs) $$ [Hdc Hc] as ⟨Hcs, Hc⟩
            · iframe)
       all_goals
         rw [ite_eq_right_of_eq_false _ _ (eq_false Hpc)]
         icases Hc with (%Hn | Hc)
         all_goals try (exfalso; exact Hpc Hn)
         ihave Hco : smOptCC (GF := GF) pc dq (some ccs) $$ [Hc]
         · simp only [smOptCC]; iexact Hc)
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged metadata, the source given back
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    isplitr [HD HDc HC Hco]
    · unfold snapDecSt
      iexists _
      iframe Hl
      simp only [snapMergeC, smDecOpt, Option.getD, Option.some_or, Option.none_or, PbDec.bytesOwn,
        List.append_nil]
      all_goals (try iframe)
      all_goals (try (ipureintro; assumption))
    · iright
      iapply (ownSnapCC_fold' src dq _ _ _ _ _ Hsnn) $$ HD HDc HC Hco Hpb

end proof

end EtcdGrove
end Perennial
