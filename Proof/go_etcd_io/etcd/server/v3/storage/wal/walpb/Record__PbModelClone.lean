/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Record__PbModelClone.lean`: a nil
record is returned as it is; otherwise a fresh `Record{}` (the empty record being decoded,
`recDecSt c recEmpty`) has the record merged into it (`PbModelMergeFrom`), which leaves it holding
`recMergeC recEmpty c = c` (`recMergeC_empty`), frozen into the owned object (`recDecSt_freeze`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelClone
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Record__PbModelMergeFrom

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

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.wp_proof
    (wp_MergeFrom :
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf := recRoC_uf l c $$ Hro
  ihave Hst : recDecSt (GF := GF) «$r0_ptr» recEmpty $$ [«$r0»]
  · unfold recDecSt
    iexists _
    iframe «$r0»
    simp only [recEmpty, recCellOwn, recBytesOwn]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» recEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), recMergeC_empty]
  imod (recDecSt_freeze «$r0_ptr» c Huf) $$ Hst with Hown
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  iframe
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
