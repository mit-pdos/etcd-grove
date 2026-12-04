/-
The proof of `Spec/google_golang_org/grpc/NewContextWithServerTransportStream.lean`, over grpc's translated body and Perennial's `context.WithValue` (at
grpc's key `streamKey{}`, an empty struct: comparable).
-/
module

public import Spec.google_golang_org.grpc.NewContextWithServerTransportStream
public import Perennial.Spec.context.WithValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [context_sem : _root_.Perennial.context.Assumptions]

/-- grpc's `streamKey` (an empty struct) is comparable. -/
theorem grpc.streamKey_comparable :
    reflect.comparableN 1 google_golang_org.grpc.streamKey.ty = some true := by
  have hu : underlying google_golang_org.grpc.streamKey.ty =
      go.StructType google_golang_org.grpc.streamKey.fields :=
    go.is_underlying
  have hf : google_golang_org.grpc.streamKey.fields = [] := by
    unfold google_golang_org.grpc.streamKey.fields; rfl
  have hm : go.layoutModelled google_golang_org.grpc.streamKey.ty = false := by
    unfold google_golang_org.grpc.streamKey.ty; decide
  simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]

theorem grpc.NewContextWithServerTransportStream.wp_proof
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG)) :
    grpc.NewContextWithServerTransportStream.spec (GF := GF) (hG := hG) := by
  intro ctx stream
  wp_start as #Hpkg
  wp_auto
  wp_apply (wp_WithValue ctx
      ⟨google_golang_org.grpc.streamKey.ty, #(zero_val google_golang_org.grpc.streamKey)⟩ _ 1
      grpc.streamKey_comparable) as %q ⟨#Hp, #Hk, #Hv⟩
  iapply HΦ
  iframe Hp Hk Hv

end proof

end EtcdGrove
end Perennial
