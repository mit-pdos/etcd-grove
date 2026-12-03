/-
The proof of `Spec/google_golang_org/grpc/metadata/NewIncomingContext.lean`, over grpc's translated
`NewIncomingContext` and Perennial's `context.WithValue` (at grpc's key, an empty struct: comparable).
-/
module

public import Spec.google_golang_org.grpc.metadata.NewIncomingContext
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
variable [package_sem : google_golang_org.grpc.metadata.Assumptions]
variable [context_sem : _root_.Perennial.context.Assumptions]

/-- grpc's `mdIncomingKey` (an empty struct) is comparable. -/
theorem metadata.mdIncomingKey_comparable :
    reflect.comparableN 1 google_golang_org.grpc.metadata.mdIncomingKey.ty = some true := by
  have hu : underlying google_golang_org.grpc.metadata.mdIncomingKey.ty =
      go.StructType google_golang_org.grpc.metadata.mdIncomingKey.fields :=
    go.is_underlying
  have hf : google_golang_org.grpc.metadata.mdIncomingKey.fields = [] := by
    unfold google_golang_org.grpc.metadata.mdIncomingKey.fields; rfl
  have hm : go.layoutModelled google_golang_org.grpc.metadata.mdIncomingKey.ty = false := by
    unfold google_golang_org.grpc.metadata.mdIncomingKey.ty; decide
  simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]

theorem metadata.NewIncomingContext.wp_proof
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG)) :
    metadata.NewIncomingContext.spec (GF := GF) (hG := hG) := by
  intro ctx md
  wp_start as #Hpkg
  wp_auto
  wp_apply (wp_WithValue ctx
      ⟨google_golang_org.grpc.metadata.mdIncomingKey.ty,
        #(zero_val google_golang_org.grpc.metadata.mdIncomingKey)⟩ _ 1
      metadata.mdIncomingKey_comparable) as %q ⟨#Hp, #Hk, #Hv⟩
  iapply HΦ
  iframe Hp Hk Hv

end proof

end EtcdGrove
end Perennial
