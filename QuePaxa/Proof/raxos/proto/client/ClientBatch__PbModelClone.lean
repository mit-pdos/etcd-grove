/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelClone.lean`: a new empty batch, the frozen
one merged into it (`PbModelMergeFrom`; `cbMergeC_empty`), owned whole (`cbDecSt_own`).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelClone
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelMergeFrom
public import QuePaxa.Proof.raxos.proto.client.ClientBatch__PbModelUnmarshal

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

set_option goose.wp.extras true

theorem raxos.proto.client.ClientBatch.PbModelClone.wp_proof
    (wp_MergeFrom : raxos.proto.client.ClientBatch.PbModelMergeFrom.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelClone.spec (GF := GF) (hG := hG) := by
  intro l c
  wp_start as #Hro
  ihave %Huf := cbRoC_uf l c $$ Hro
  ihave %Hl : ⌜l ≠ null⌝ $$ [Hro]
  · iunfold cbRoC at Hro
    icases Hro with ⟨%ms, %ps, %H, -⟩
    ipureintro; exact H
  wp_auto
  simp only [decide_eq_false Hl]
  wp_auto
  ihave Hst := cbDecSt_empty (GF := GF) «$r0_ptr» _ rfl rfl rfl rfl (stateOk_zero _) $$ «$r0»
  wp_apply (wp_MergeFrom «$r0_ptr» l cbEmpty c) $$ [$Hst $Hro] as Hst
  rw [cbMergeC_empty]
  (try wp_auto)
  iapply HΦ
  iapply cbDecSt_own _ c Huf $$ Hst

end proof

end Perennial
