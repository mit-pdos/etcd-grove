/-
Proof of `Spec/google_golang_org/protobuf/proto/MarshalCachedPbOwnedFail.lean` (#37, 2026-12-04): as
`proto.MarshalCachedPbOwned`'s, over `wp_modelMarshalCachedFail_owned` (`PbMarshalFailWp.lean`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalCachedPbOwnedFail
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

theorem proto.MarshalCachedPbOwnedFail.wp_proof : proto.MarshalCachedPbOwnedFail.spec (GF := GF) (hG := hG) := by
  intro I hok O hown hfo o dq l c hm hs
  have hty := hok.1
  wp_start as ⟨Ho, Hown⟩
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_modelMarshalCachedFail_owned I O hown hfo _ rfl rfl l c slice.nil [] hm (by simpa using hs))
    $$ [$Hown $Hnil $Hnilc] as %out %err ⟨Hown, -, -, %Herr⟩
  obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
    cases err with
    | nil => exact absurd rfl Herr
    | ok i => exact ⟨i, rfl⟩
  by_cases h0 : out.len = W64 0
  · simp only [h0, decide_true]
    wp_auto
    iapply HΦ
    iframe Ho Hown
    ipureintro; exact Herr
  · simp only [h0, decide_false]
    wp_auto
    iapply HΦ
    iframe Ho Hown
    ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
