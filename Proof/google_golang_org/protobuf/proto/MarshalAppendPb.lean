/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalAppendPb.lean` (#37 S3c-generic, 2026-12-03;
until then the trust-boundary axiom): `o.MarshalAppend(b, m)` with the zero options, of a non-nil
interface, is `o.modelMarshal(b, modelOf(m))` (`models/protobuf-go/proto/encode.go`, `model.go`:
`wp_modelMarshal_pb`, over `PbCodecOk`, `pbRegistryOk`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendPb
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

theorem proto.MarshalAppendPb.wp_proof : proto.MarshalAppendPb.spec (GF := GF) (hG := hG) := by
  intro I hI o dq l c b xs hm hs
  have hok := pbRegistryOk I hI
  have hty := hok.1
  wp_start as ⟨Ho, #Hro, Hb, Hcap⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelOf_pb I hty l)
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshal_pb I hok _ rfl rfl l c b xs hm (by omega))
    $$ [$Hro $Hb $Hcap] as %b' ⟨Hb', Hcap', %Hk⟩
  iapply HΦ
  iframe
  ipureintro
  exact Hk

end proof

end EtcdGrove
end Perennial
