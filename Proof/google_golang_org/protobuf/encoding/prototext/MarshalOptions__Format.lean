/-
The proof of `Spec/google_golang_org/protobuf/encoding/prototext/MarshalOptions__Format.lean`: a non-`nil` interface goes to `modelFormat`.
-/
module

public import Spec.google_golang_org.protobuf.encoding.prototext.MarshalOptions__Format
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

theorem prototext.MarshalOptions.Format.wp_proof
    (wp_modelFormat : prototext.MarshalOptions.modelFormat.spec (GF := GF) (hG := hG)) :
    prototext.MarshalOptions.Format.spec (GF := GF) (hG := hG) := by
  intro o T v P Q h1 h2 h3 h4 hT hm
  wp_start as HP
  wp_auto
  wp_apply (wp_modelFormat o T v P Q h1 h2 h3 h4 hT hm) $$ [$HP] as %s HQ
  try wp_auto
  iapply HΦ $$ HQ

end proof

end EtcdGrove
end Perennial
