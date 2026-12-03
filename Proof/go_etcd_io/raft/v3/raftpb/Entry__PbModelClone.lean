/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Entry__PbModelClone.lean`: a nil entry is returned as is;
otherwise a fresh `Entry{}` (`entDecSt_zero`, the empty entry), the source merged into it
(`PbModelMergeFrom`; `entMergeC_empty`: it then holds exactly the source's content), frozen into the
decoded object (`entDecSt_freeze`, the unknown fields valid at `Entry`'s schema from the source's
`pbMsg`). As `walpb.Record`'s.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelClone
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelMergeFrom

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

theorem raftpb.Entry.PbModelClone.wp_proof
    (wp_MergeFrom : raftpb.Entry.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raftpb.Entry.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as Hl
  wp_auto
  wp_if_destruct
  · iapply HΦ
    simp only
    ipureintro; trivial
  icases Hl with (%Hn | #Hro)
  · exfalso; exact Hif Hn
  ihave %Huf : ⌜ufWire entrySchema c.uf⌝ $$ []
  · iunfold entRoC at Hro
    icases Hro with ⟨%pt, %pi, %pty, %ds, -, -, -, -, -, -, -, -, -, #Hpb⟩
    iapply pbMsg_uf_entry $$ Hpb
  ihave Hst := entDecSt_zero (GF := GF) «$r0_ptr» $$ «$r0»
  wp_apply +noauto (wp_MergeFrom «$r0_ptr» entEmpty l c) $$ [Hst] as Hst
  · iframe; iright; iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif), entMergeC_empty]
  imod (entDecSt_freeze «$r0_ptr» c Huf ⊤) $$ Hst with Hown
  wp_auto
  iapply HΦ
  rw [ite_eq_right_of_eq_false _ _ (eq_false Hif)]
  iexists «$r0_ptr»
  iframe
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
