/-
The proof of `Spec/google_golang_org/grpc/internal/grpcsync/Event__Done.lean`, over grpc's
translated `Event.Done`.
-/
module

public import Spec.google_golang_org.grpc.internal.grpcsync.Event__Done

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.internal.grpcsync.Assumptions]

theorem grpcsync.Event.Done.wp_proof : grpcsync.Event.Done.spec (GF := GF) (hG := hG) := by
  intro e ch dq
  wp_start as Hc
  wp_auto
  iapply HΦ
  iexact Hc

end proof

end EtcdGrove
end Perennial
