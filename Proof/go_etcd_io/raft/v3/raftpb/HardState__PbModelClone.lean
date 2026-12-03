/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/HardState__PbModelClone.lean`: a nil hard state is
returned as is; otherwise a fresh `HardState{}` (`hsDecSt_zero`), the source merged into it
(`PbModelMergeFrom`; `hsMergeC_empty`: it then holds exactly the source's content), made the decoded
object (`hsDecSt_freeze`, the unknown fields valid at `HardState`'s schema: `hsRoC_uf`). As
`raftpb.Entry`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelClone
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

theorem raftpb.HardState.PbModelClone.wp_proof
    (wp_MergeFrom : raftpb.HardState.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.HardState.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := hsRoC_uf l c $$ Hro
  ihave Hst := hsDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» hsEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), hsMergeC_empty]
  imod (hsDecSt_freeze «$r0_ptr» c Huf) $$ Hst with Hown
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  iframe
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
