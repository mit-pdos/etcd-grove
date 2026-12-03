/-
The proof of `grpc.clientTransportStream.Context`
(`Spec/google_golang_org/grpc/clientTransportStream__Context.lean`): one load.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__Context

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.clientTransportStream.Context.wp_proof :
    grpc.clientTransportStream.Context.spec (GF := GF) (hG := hG) := by
  intro s v dq
  wp_start as Hf
  wp_auto
  iapply HΦ
  iexact Hf

end proof

end EtcdGrove
end Perennial
