/-
Proof of `Spec/google_golang_org/protobuf/proto/MarshalAppendCachedPbOwnedFail.lean` (#37, 2026-12-04): as
`proto.MarshalAppendCachedPbOwned`'s, over `wp_modelMarshalCachedFail_owned` (`PbMarshalFailWp.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPbOwnedFail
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

theorem proto.MarshalAppendCachedPbOwnedFail.wp_proof : proto.MarshalAppendCachedPbOwnedFail.spec (GF := GF) (hG := hG) := by
  intro I hok O hown hfo o dq l c b xs hm hs
  have hty := hok.1
  wp_start as ⟨Ho, Hown, Hb, Hcap⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshalCachedFail_owned I O hown hfo _ rfl rfl l c b xs hm (by omega))
    $$ [$Hown $Hb $Hcap] as %b' %err ⟨Hown, Hbuf, Hkeep, %Herr⟩
  iapply HΦ
  iframe Ho Hown
  isplitl [Hbuf]
  · iexact Hbuf
  isplitl [Hkeep]
  · iexact Hkeep
  ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
