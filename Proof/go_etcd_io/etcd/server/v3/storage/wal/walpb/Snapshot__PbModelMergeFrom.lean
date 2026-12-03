/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelMergeFrom.lean`: a nil
destination panics (it is not: `wsnapDecSt` owns it), a nil source returns; then each set `Index`/`Term`
of the frozen source is copied into a fresh cell of the destination; a set conf state (raft's `csPtsCC`
at `DFrac.discard`, `walCsRoC_csPtsCC`) is merged into the destination's (allocated as `ConfState{}`,
`csDecSt_zero`, if nil) by raft's `ConfState.PbModelMergeFrom`; the source's unknown fields (frozen in
`snapHidden`, raft's `pbMsg`) are appended. As raft's `SnapshotMetadata`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelMergeFrom
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 2000000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelMergeFrom.wp_proof
    (wp_csMerge : raftpb.ConfState.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro l c src cs
  wp_start as ⟨Hst, Hsrc⟩
  iunfold wsnapDecSt at Hst
  icases Hst with ⟨%v, Hl, Hdi, Hdt, Hdc, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  icases Hsrc with (%Hsn | Hm)
  · subst Hsn
    wp_auto
    iapply HΦ
    simp only [ite_true]
    unfold wsnapDecSt
    iexists v
    iframe
  iunfold walSnapRoC at Hm
  icases Hm with ⟨%pi, %pt, %pc, %Hsnn, #HI, #HIc, #HT, #HTc, #HC, #Hc, #Hpb⟩
  iunfold snapHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨#Hinv, ⟨%us, #HU, #HUs⟩, %Huf⟩
  simp only [decide_eq_false Hsnn]
  wp_auto
  rcases cs with ⟨index, term, confState, u⟩
  rcases c with ⟨ci, ct, cconf, cu⟩
  simp only at Huf ⊢
  -- `Index`
  all_goals cases index
  all_goals ihave #HIc' := HIc
  all_goals (iunfold recCell at HIc'; try simp only)
  all_goals first
    | (icases HIc' with %Hpi; subst Hpi; wp_auto)
    | (ihave %Hpi := typedPointsto_not_null pi _ _ $$ HIc'
       try wp_auto
       simp only [decide_eq_false Hpi, Bool.not_false]
       wp_auto)
  -- `Term`
  all_goals cases term
  all_goals ihave #HTc' := HTc
  all_goals (iunfold recCell at HTc'; try simp only)
  all_goals first
    | (icases HTc' with %Hpt; subst Hpt; wp_auto)
    | (ihave %Hpt := typedPointsto_not_null pt _ _ $$ HTc'
       try wp_auto
       simp only [decide_eq_false Hpt, Bool.not_false]
       wp_auto)
  -- `ConfState`: merged into the destination's (allocated if nil)
  all_goals rcases confState with _ | ccs
  all_goals iunfold walCsOptRoC at Hc
  all_goals first
    | (icases Hc with %Hpc
       subst Hpc
       wp_auto)
    | (ihave Hcc := walCsRoC_csPtsCC pc ccs $$ Hc
       ihave %Hpc := csPtsCC_ne_null _ _ _ _ $$ Hcc
       simp only [decide_eq_false Hpc, Bool.not_false]
       wp_auto
       rcases cconf with _ | cc0
       all_goals simp only [WalSnapC.csC, Option.map, csDecOpt]
       all_goals first
         | (icases Hdc with %Hdc
            rw [Hdc]
            wp_auto
            ihave Hcs := csDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
            simp only
            wp_apply +noauto (wp_csMerge «$r0_ptr» csEmpty pc DFrac.discard ccs.toCSC false) $$ [Hcs Hcc] as ⟨Hcs, -⟩
            · iframe; iright; iexact Hcc)
         | (ihave %Hdcn := csDecSt_ne_null _ _ $$ Hdc
            simp only [decide_eq_false Hdcn]
            wp_auto
            wp_apply +noauto (wp_csMerge _ _ pc DFrac.discard ccs.toCSC false) $$ [Hdc Hcc] as ⟨Hcs, -⟩
            · iframe; iright; iexact Hcc)
       all_goals rw [ite_eq_right_of_eq_false _ _ (eq_false Hpc)])
  -- the unknown fields
  all_goals try wp_auto
  all_goals (ihave %Hul := ownSlice_len _ _ _ $$ HUs)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  -- the merged snapshot
  all_goals
    iapply HΦ
    rw [ite_eq_right_of_eq_false _ _ (eq_false Hsnn)]
    unfold wsnapDecSt
    iexists _
    iframe Hl
    simp only [wsnapMergeC, WalSnapC.csC, csDecOpt, Option.map, Option.getD, Option.some_or,
      Option.none_or, recCellOwn, List.append_nil, WalCsC.toCSC_ofCSC]
  all_goals (try iframe)

end proof

end EtcdGrove
end Perennial
