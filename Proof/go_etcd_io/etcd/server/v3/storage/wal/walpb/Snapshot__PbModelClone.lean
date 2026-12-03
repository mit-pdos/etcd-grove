/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__PbModelClone.lean`: a nil
`*walpb.Snapshot` is returned as is; otherwise a fresh `Snapshot{}` (`wsnapDecSt_zero`, the empty
snapshot), the source merged into it (`PbModelMergeFrom`; `wsnapMergeC_empty`: it then holds exactly the
source's content). As raft's `SnapshotMetadata`'s.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelClone
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelMergeFrom

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

set_option goose.wp.extras true

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.wp_proof
    (wp_MergeFrom : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | Hm)
  all_goals try (exfalso; exact Hif Hn)
  ihave Hst := wsnapDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» wsnapEmpty l c) $$ [Hst Hm] as Hst
  · iframe
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), wsnapMergeC_empty]
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  iframe
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
