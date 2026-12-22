/-
The proof of `Spec/github_com/golang/protobuf/proto/MessageV2.lean`: the model's `MessageV2` compares `m` with
nil (it is not: an interface holding a value) and asserts it to `protoreflect.ProtoMessage`, which the premise
makes succeed; the trusted `stuck` after it is not reached. No axiom.
-/
module

public import Spec.github_com.golang.protobuf.proto.MessageV2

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
variable [github_com.golang.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.MessageV2.wp_proof : proto.MessageV2.spec (GF := GF) (hG := hG) := by
  intro t v hmsg
  wp_start as #Hinit
  wp_auto
  simp only [hmsg, ↓reduceIte]
  wp_auto
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
