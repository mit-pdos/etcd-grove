/-
The proof of `QuePaxa/Spec/raxos/replica/src/RecorderResponse__PbModelReset.lean` (#37 S4 QuePaxa, pb37-h-qpx3; `mvccpb.Event`'s): the store of the
zero struct.
-/
module

public import QuePaxa.Spec.raxos.replica.src.RecorderResponse__PbModelReset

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

theorem QpxRecorderResponse.PbModelReset.wp_proof : QpxRecorderResponse.PbModelReset.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as Hl
  iunfold qpRrAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
