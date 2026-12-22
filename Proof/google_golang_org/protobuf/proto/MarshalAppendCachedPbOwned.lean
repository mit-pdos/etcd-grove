/-
The proof of `Spec/google_golang_org/protobuf/proto/MarshalAppendCachedPbOwned.lean` (#37 S4.0, 2026-12-03):
`o.MarshalAppend(b, m)` is `o.modelMarshal(b, modelOf(m))` (`models/protobuf-go/proto/encode.go`,
`model.go`), with `UseCachedSize`: `wp_modelMarshalCached_owned` (`PbOwnedWp.lean`), over `PbOwnedOk`. As
`proto.MarshalAppendCachedPb`'s. No axiom.
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalAppendCachedPbOwned
public import Proof.google_golang_org.protobuf.proto.PbOwnedWp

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

theorem proto.MarshalAppendCachedPbOwned.wp_proof :
    proto.MarshalAppendCachedPbOwned.spec (GF := GF) (hG := hG) := by
  intro I hok O hown o dq l c b xs hm hs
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
  wp_apply (wp_modelMarshalCached_owned I O hown _ rfl rfl l c b xs hm (by omega))
    $$ [$Hown $Hb $Hcap] as %b' ⟨Hown, Hb', Hcap', Hk⟩
  iapply HΦ
  iframe

end proof

end EtcdGrove
end Perennial
