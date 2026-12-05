/-
Proof of `Spec/google_golang_org/grpc/encoding/proto/messageV2Of.lean` (#81 K-a1, 2026-12-04): the type
switch decided by whether `*T` has the v1 methods; either case returns the message itself.
-/
module

public import Spec.google_golang_org.grpc.encoding.proto.messageV2Of
public import Spec.google_golang_org.protobuf.protoadapt.MessageV2Of

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.encoding.proto.Assumptions]

theorem grpc.encoding.proto.messageV2Of.wp_proof
    (wp_MessageV2Of : protoadapt.MessageV2Of.spec (GF := GF) (hG := hG)) :
    grpc.encoding.proto.messageV2Of.spec (GF := GF) (hG := hG) := by
  intro I hok l
  have hmsg := hok.2.1
  -- goose writes the alias `MessageV2 = proto.Message` as the named type spelled out
  have hty : google_golang_org.protobuf.protoadapt.MessageV2.ty =
      google_golang_org.protobuf.proto.Message.ty := by
    unfold google_golang_org.protobuf.protoadapt.MessageV2.ty google_golang_org.protobuf.proto.Message.ty
      google_golang_org.protobuf.reflect.protoreflect.ProtoMessage.ty
    rfl
  wp_start
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.google_golang_org.grpc.encoding.proto $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, -, -, -, #Hpa, -⟩
  rw [hty]
  wp_auto
  by_cases h1 : go.typeSetContains (go.GoType.PointerType I.data.ty)
      google_golang_org.protobuf.protoadapt.MessageV1.ty = true
  · simp only [h1, ↓reduceIte]
    wp_auto
    wp_apply wp_MessageV2Of I hok l $$ Hpa
    iapply HΦ
    itrivial
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    simp only [hmsg, ↓reduceIte]
    wp_auto
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
