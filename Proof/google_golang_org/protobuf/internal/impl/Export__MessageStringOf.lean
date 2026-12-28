/-
The proof of `Spec/google_golang_org/protobuf/internal/impl/Export__MessageStringOf.lean`: `Format`'s, at the zero options.
-/
module

public import Spec.google_golang_org.protobuf.internal.impl.Export__MessageStringOf
public import Spec.google_golang_org.protobuf.encoding.prototext.MarshalOptions__Format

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
variable [google_golang_org.protobuf.internal.impl.Assumptions]

set_option goose.wp.extras true

theorem impl.Export.MessageStringOf.wp_proof
    (wp_Format : prototext.MarshalOptions.Format.spec (GF := GF) (hG := hG)) :
    impl.Export.MessageStringOf.spec (GF := GF) (hG := hG) := by
  intro x T v P Q hT hm
  wp_start as HP
  wp_auto
  wp_apply (wp_Format _ T v P Q rfl rfl rfl rfl hT hm) $$ [$HP] as %s HQ
  try wp_auto
  iapply HΦ $$ HQ

end proof

end EtcdGrove
end Perennial
