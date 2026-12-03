/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__PbModelClone.lean`: a nil `*SnapshotMetadata` is returned as
is; otherwise a fresh `SnapshotMetadata{}` (`smDecSt_zero`, the empty message), the source merged into it
(`PbModelMergeFrom`; `smMergeC_empty`: it then holds exactly the source's content). As `Entry`'s, without
the freezing (no registered instance).
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__PbModelClone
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

theorem raftpb.SnapshotMetadata.PbModelClone.wp_proof
    (wp_MergeFrom : raftpb.SnapshotMetadata.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.SnapshotMetadata.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l dq c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | Hm)
  all_goals try (exfalso; exact Hif Hn)
  ihave Hst := smDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» smEmpty l dq c) $$ [Hst Hm] as ⟨Hst, Hm⟩
  · iframe
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), smMergeC_empty]
  icases Hm with (%Hn | Hm)
  all_goals try (exfalso; exact Hif Hn)
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  iframe
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
