/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse_Proposal__PbModelIsNil.lean`: the comparison.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse_Proposal__PbModelIsNil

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

theorem QpxRecorderResponse_Proposal.PbModelIsNil.wp_proof : QpxRecorderResponse_Proposal.PbModelIsNil.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
