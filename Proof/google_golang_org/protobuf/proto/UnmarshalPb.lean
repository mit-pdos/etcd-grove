/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalPb.lean` (#37 S3c-generic, 2026-12-03; until
then the trust-boundary axiom): `Unmarshal(b, m)` is `UnmarshalOptions{RecursionLimit:
DefaultRecursionLimit}.modelUnmarshal(b, m)`, the default options, so `modelOf(m).PbModelUnmarshal(b)`
(`models/protobuf-go/proto/model.go`), whose contract at a registered type is `PbCodecOk`'s
(`pbRegistryOk`, `PbRegistry.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalPb
public import Proof.google_golang_org.protobuf.proto.PbRegistry
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp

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
variable [google_golang_org.protobuf.proto.Assumptions]

set_option goose.wp.extras true

theorem proto.UnmarshalPb.wp_proof : proto.UnmarshalPb.spec (GF := GF) (hG := hG) := by
  intro I hI b bs dq l
  obtain ⟨hty, -, fresh, -, -, -, -, wp_Unmarshal, -⟩ := pbRegistryOk I hI
  wp_start as ⟨Hb, Hl⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelOf_pb I hty l)
  wp_apply (wp_Unmarshal b bs dq l) $$ [$Hl $Hb] as %err Hr
  iapply HΦ
  iexact Hr

end proof

end EtcdGrove
end Perennial
