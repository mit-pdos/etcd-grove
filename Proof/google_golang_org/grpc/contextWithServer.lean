/-
The proof of `Spec/google_golang_org/grpc/contextWithServer.lean`, over grpc's translated body and Perennial's `context.WithValue` (at
grpc's key `serverKey{}`, an empty struct: comparable).
-/
module

public import Spec.google_golang_org.grpc.contextWithServer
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

/-- grpc's `serverKey` (an empty struct) is comparable. -/
theorem grpc.serverKey_comparable :
    reflect.comparableN 1 google_golang_org.grpc.serverKey.ty = some true := by
  have hu : underlying google_golang_org.grpc.serverKey.ty =
      go.StructType google_golang_org.grpc.serverKey.fields :=
    go.is_underlying
  have hf : google_golang_org.grpc.serverKey.fields = [] := by
    unfold google_golang_org.grpc.serverKey.fields; rfl
  have hm : go.layoutModelled google_golang_org.grpc.serverKey.ty = false := by
    unfold google_golang_org.grpc.serverKey.ty; decide
  simp [reflect.comparableN, hu, hf, hm, reflect.allTrue]

theorem grpc.contextWithServer.wp_proof
    (wp_WithValue : _root_.Perennial.context.WithValue.spec (GF := GF) (hG := hG)) :
    grpc.contextWithServer.spec (GF := GF) (hG := hG) := by
  intro ctx gs
  wp_start as #Hpkg
  wp_auto
  wp_apply (wp_WithValue ctx
      ⟨google_golang_org.grpc.serverKey.ty, #(zero_val google_golang_org.grpc.serverKey)⟩ _ 1
      grpc.serverKey_comparable) as %q ⟨#Hp, #Hk, #Hv⟩
  iapply HΦ
  iframe Hp Hk Hv

end proof

end EtcdGrove
end Perennial
