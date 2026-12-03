/-
The proof of `Spec/google_golang_org/protobuf/protoadapt/MessageV2Of.lean` (#37, 2026-12-03): the model's
`MessageV2Of` (`models/protobuf-go/protoadapt/convert.go`) compares `m` with nil (it is not: an interface
holding a `*T`) and asserts it to `MessageV2` (`proto.Message`), which `PbCodecOk`'s second conjunct
makes succeed; the trusted `stuck` after it is not reached. No axiom.
-/
module

public import Spec.google_golang_org.protobuf.protoadapt.MessageV2Of

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.protoadapt.Assumptions]

set_option goose.wp.extras true

theorem protoadapt.MessageV2Of.wp_proof : protoadapt.MessageV2Of.spec (GF := GF) (hG := hG) := by
  intro I hok l
  obtain ⟨-, hmsg, -⟩ := hok
  -- goose writes the alias `MessageV2 = proto.Message` (itself an alias of `protoreflect.ProtoMessage`)
  -- as the named type spelled out, not as `ProtoMessage.ty` (irreducible): the same type
  have hty : google_golang_org.protobuf.protoadapt.MessageV2.ty =
      google_golang_org.protobuf.proto.Message.ty := by
    unfold google_golang_org.protobuf.protoadapt.MessageV2.ty google_golang_org.protobuf.proto.Message.ty
      google_golang_org.protobuf.reflect.protoreflect.ProtoMessage.ty
    rfl
  wp_start as #Hinit
  rw [hty]
  wp_auto
  simp only [hmsg, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
