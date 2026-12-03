/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__PbModelMergeFrom.lean`: a nil source returns at
once; otherwise a set `ConfState` is merged into the destination's (a fresh `ConfState{}` if nil,
`csDecSt_zero`) by `ConfState.PbModelMergeFrom`, `Index` and `Term` are copied into fresh cells if set,
and a non-empty source's unknown fields appended: `smMergeC`. As `Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelMergeFrom
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelMergeFrom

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
theorem raftpb.SnapshotMetadata.PbModelMergeFrom.wp_proof
    (wp_csMerge : raftpb.ConfState.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.SnapshotMetadata.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src dq cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold smDecSt at Hst
  icases Hst with ⟨%v, Hl, Hdc, Hdi, Hdt, Hu, Hucap⟩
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
    · unfold smDecSt
      iexists v
      iframe
    · ileft; ipureintro; trivial
  iunfold smPtsCC at Hm
  icases Hm with ⟨%pc, %pi, %pt, %Hsnn, HC, Hc, HI, #HIc, HT, #HTc, #Hpb⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨confState, index, term, u⟩
  rcases c with ⟨cconf, ci, ct, cu⟩
  simp only at Huf ⊢
  -- `ConfState`: merged into the destination's (allocated if nil)
  rcases confState with _ | ccs
  all_goals iunfold csOptCC at Hc
  all_goals first
    | (icases Hc with %Hpc
       subst Hpc
       wp_auto
       ihave Hco : csOptCC (GF := GF) null dq none $$ []
       · simp only [csOptCC]; ipureintro; trivial)
    | (ihave %Hpc : ⌜pc ≠ null⌝ $$ [Hc]
       · icases Hc with (Hc | Hc)
         · iapply csPtsCC_ne_null $$ Hc
         · iapply csPtsCC_ne_null $$ Hc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       rcases cconf with _ | cc0
       all_goals simp only [csDecOpt]
       all_goals first
         | (icases Hdc with %Hdc
            rw [Hdc]
            wp_auto
            ihave Hcs := csDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
            simp only
            icases Hc with (Hc | Hc)
            all_goals
              wp_apply +noauto (wp_csMerge «$r0_ptr» csEmpty pc _ ccs _) $$ [Hcs Hc] as ⟨Hcs, Hc⟩
              · iframe)
         | (ihave %Hdcn := csDecSt_ne_null _ _ $$ Hdc
            simp only [decide_eq_false Hdcn]
            wp_auto
            icases Hc with (Hc | Hc)
            all_goals
              wp_apply +noauto (wp_csMerge _ _ pc _ ccs _) $$ [Hdc Hc] as ⟨Hcs, Hc⟩
              · iframe)
       all_goals
         rw [ite_eq_right_of_eq_false _ _ (eq_false Hpc)]
         icases Hc with (%Hn | Hc)
         all_goals try (exfalso; exact Hpc Hn)
         ihave Hco : csOptCC (GF := GF) pc dq (some ccs) $$ [Hc]
         · simp only [csOptCC]
           first | (ileft; iexact Hc) | (iright; iexact Hc))
  -- `Index`
  all_goals cases index
  all_goals ihave #HIc' := HIc
  all_goals (iunfold optCell at HIc'; try simp only)
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       try wp_auto
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto)
  -- `Term`
  all_goals cases term
  all_goals ihave #HTc' := HTc
  all_goals (iunfold optCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       try wp_auto
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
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
    isplitr [HC Hco HI HT]
    · unfold smDecSt
      iexists _
      iframe Hl
      simp only [smMergeC, csDecOpt, Option.getD, Option.some_or, Option.none_or, PbDec.cellOwn,
        List.append_nil]
      all_goals (try iframe)
      all_goals (try (ipureintro; assumption))
    · iright
      iapply (smPtsCC_fold src dq ⟨_, _, _, _⟩ _ _ _ Hsnn) $$ HC Hco HI HIc HT HTc Hpb

end proof

end EtcdGrove
end Perennial
