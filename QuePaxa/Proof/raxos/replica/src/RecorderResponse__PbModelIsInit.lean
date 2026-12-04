/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelIsInit.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s): the constant.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelIsInit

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

theorem QpxRecorderResponse.PbModelIsInit.wp_proof : QpxRecorderResponse.PbModelIsInit.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
