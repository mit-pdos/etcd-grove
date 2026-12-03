/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/HardState__PbModelMergeFrom.lean`: field by field (`Term`,
`Vote`, `Commit`: a fresh cell holding the source's value; the source's unknown fields, frozen, appended when there are any), the hard state after each
step holding the corresponding prefix of `hsMergeC c cs`. As `raftpb.Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

theorem raftpb.HardState.PbModelMergeFrom.wp_proof :
    raftpb.HardState.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold hsDecSt at Hst
  icases Hst with ⟨%v, Hl, Ht, Hv, Hc, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hro)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold hsDecSt
    iexists v
    iframe
  iunfold hsRoC at Hro
  iunfold hsCells at Hro
  icases Hro with ⟨⟨%pt, %pv, %pc, %Hsnn, #HT, #HTc, #HV, #HVc, #HC, #HCc⟩, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨term, vote, commit, u⟩
  simp only at Huf ⊢
  -- `Term`
  cases term
  all_goals (iunfold optCell at HTc; simp only)
  all_goals first
    | (icases HTc with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- `Vote`
  all_goals cases vote
  all_goals (iunfold optCell at HVc; simp only)
  all_goals first
    | (icases HVc with %Hpv; subst Hpv; wp_auto)
    | (ihave %Hpv := typedPointsto_not_null pv _ _ $$ HVc
       simp only [decide_eq_false Hpv, Bool.not_false]
       wp_auto)
  -- `Commit`
  all_goals cases commit
  all_goals (iunfold optCell at HCc; simp only)
  all_goals first
    | (icases HCc with %Hpc; subst Hpc; wp_auto)
    | (ihave %Hpc := typedPointsto_not_null pc _ _ $$ HCc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto)
  -- the unknown fields
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged hard state
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold hsDecSt
    iexists _
    iframe Hl
    simp only [hsMergeC, Option.some_or, Option.none_or, PbDec.cellOwn, List.append_nil]
  all_goals iframe

end proof

end EtcdGrove
end Perennial
