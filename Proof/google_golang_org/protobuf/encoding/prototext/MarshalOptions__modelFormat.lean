/-
The proof of `Spec/google_golang_org/protobuf/encoding/prototext/MarshalOptions__modelFormat.lean`: the type assertion succeeds, no option is set, and the method is called.
-/
module

public import Spec.google_golang_org.protobuf.encoding.prototext.MarshalOptions__modelFormat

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
variable [google_golang_org.protobuf.encoding.prototext.Assumptions]

set_option goose.wp.extras true

theorem prototext.MarshalOptions.modelFormat.wp_proof :
    prototext.MarshalOptions.modelFormat.spec (GF := GF) (hG := hG) := by
  intro o T v P Q h1 h2 h3 h4 hT hm
  wp_start as HP
  wp_auto
  simp only [hT, ↓reduceIte]
  wp_auto
  iterate 4
    try simp only [h1, h2, h3, h4, _root_.decide_true, Bool.not_true]
    try wp_auto
  wp_apply hm $$ HP as %s HQ
  try wp_auto
  iapply HΦ $$ HQ

end proof

end EtcdGrove
end Perennial
