/-
The proof of `Spec/google_golang_org/grpc/internal/status/RawStatusProto.lean`, over grpc's
translated `RawStatusProto`.
-/
module

public import Spec.google_golang_org.grpc.internal.status.RawStatusProto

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
variable [package_sem : google_golang_org.grpc.internal.status.Assumptions]

theorem istatus.RawStatusProto.wp_proof : istatus.RawStatusProto.spec (GF := GF) (hG := hG) := by
  intro s c m
  unfold status.statusAt
  rw [status.statusAtRaw_eq]
  wp_start as ⟨%hs, #⟨%p, #Hsp, #Hp⟩⟩
  wp_auto
  rw [decide_eq_false hs]
  wp_auto
  iapply HΦ
  iexact Hp

end proof

end EtcdGrove
end Perennial
