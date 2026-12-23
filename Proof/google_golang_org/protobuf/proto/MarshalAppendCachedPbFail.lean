/-
Proof of `Spec/google_golang_org/protobuf/proto/MarshalAppendCachedPbFail.lean` (#37, 2026-12-04): as
`proto.MarshalAppendCachedPb`'s, over `wp_modelMarshalCachedFail_pb` (`PbMarshalFailWp.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPbFail
public import Proof.google_golang_org.protobuf.proto.PbMarshalFailWp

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

theorem proto.MarshalAppendCachedPbFail.wp_proof : proto.MarshalAppendCachedPbFail.spec (GF := GF) (hG := hG) := by
  intro I hI o dq l c b xs hm hs
  have hty := hI.1
  wp_start as ⟨Ho, #Hro, #Hpf, Hb, Hcap⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshalCachedFail_pb I _ rfl rfl l c b xs hm (by omega))
    $$ [$Hro $Hpf $Hb $Hcap] as %b' %err ⟨Hbuf, Hkeep, %Herr⟩
  iapply HΦ
  iframe Ho
  isplitl [Hbuf]
  · iexact Hbuf
  isplitl [Hkeep]
  · iexact Hkeep
  ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
