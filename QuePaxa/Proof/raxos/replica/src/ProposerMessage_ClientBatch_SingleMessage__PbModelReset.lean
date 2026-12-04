/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch_SingleMessage__PbModelReset.lean`: the store of the
zero struct.
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelReset

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]

set_option goose.wp.extras true

theorem QpxProposerMessage_ClientBatch_SingleMessage.PbModelReset.wp_proof : QpxProposerMessage_ClientBatch_SingleMessage.PbModelReset.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as Hl
  iunfold qpPmSingleAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
