/-
The proof of `Spec/github_com/golang/protobuf/proto/CompactTextString.lean`: the type assertion succeeds and the method is called.
-/
module

public import Spec.github_com.golang.protobuf.proto.CompactTextString

@[expose] public section

set_option linter.iris.style.nameCheck false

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

theorem proto.CompactTextString.wp_proof :
    proto.CompactTextString.spec (GF := GF) (hG := hG) := by
  intro T v P Q hT hm
  wp_start as HP
  wp_auto
  simp only [hT, ↓reduceIte]
  wp_auto
  wp_apply hm $$ HP as %s HQ
  try wp_auto
  iapply HΦ $$ HQ

end proof

end EtcdGrove
end Perennial
