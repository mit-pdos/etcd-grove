/-
The proof of `Spec/google_golang_org/protobuf/types/known/wrapperspb/StringValue__PbModelReset.lean`: the store of the
zero struct.
-/
module

public import Spec.google_golang_org.protobuf.types.known.wrapperspb.StringValue__PbModelReset

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb WrappersPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.protobuf.types.known.wrapperspb.Assumptions]

set_option goose.wp.extras true

theorem StringValue.PbModelReset.wp_proof : StringValue.PbModelReset.spec (GF := GF) (hG := hG) := by
  intro l
  wp_start as Hl
  iunfold strValAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
