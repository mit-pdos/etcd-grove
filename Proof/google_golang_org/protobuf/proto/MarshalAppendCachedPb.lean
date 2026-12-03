/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalAppendCachedPb.lean` (#37 S3; until 2026-12-03 an
interim trust-boundary axiom, branch `pb37-cacheghost/2026-12-03`): `o.MarshalAppend(b, m)` is
`o.modelMarshal(b, modelOf(m))` (`models/protobuf-go/proto/encode.go`, `model.go`), here with
`UseCachedSize`: `wp_modelMarshalCached_pb`, over `PbCodecOk` (`pbRegistryOk`) and the witness
`pbCacheFresh`, whose `PbFreshOk` makes the cached size the size and the cached append the encoding.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPb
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

theorem proto.MarshalAppendCachedPb.wp_proof :
    proto.MarshalAppendCachedPb.spec (GF := GF) (hG := hG) := by
  intro I hI o dq l c b xs hm hs
  have hok := pbRegistryOk I hI
  have hty := hok.1
  wp_start as ⟨Ho, #Hro, #Hpf, Hb, Hcap⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelOf_pb I hty l)
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshalCached_pb I hok _ rfl rfl l c b xs hm (by omega))
    $$ [$Hro $Hpf $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
