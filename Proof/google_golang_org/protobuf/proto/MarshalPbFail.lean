/-
Proof of `Spec/google_golang_org/protobuf/proto/MarshalPbFail.lean` (#37, 2026-12-04): `modelOf`, then
`wp_modelMarshalFail_pb` (`PbMarshalFailWp.lean`); the empty-result branch is not taken (the error is not
`nil`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalPbFail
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

theorem proto.MarshalPbFail.wp_proof : proto.MarshalPbFail.spec (GF := GF) (hG := hG) := by
  intro I hI O hfo l c hm hs
  obtain ⟨hty, -⟩ := hI
  wp_start as #Hro
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (wp_modelMarshalFail_pb I O hfo _ rfl rfl l c slice.nil [] hm (by simpa using hs))
    $$ [$Hro $Hnil $Hnilc] as %out %err ⟨-, -, %Herr⟩
  obtain ⟨i, rfl⟩ : ∃ i, err = GoInterface.ok i := by
    cases err with
    | nil => exact absurd rfl Herr
    | ok i => exact ⟨i, rfl⟩
  by_cases h0 : out.len = W64 0
  · simp only [h0, decide_true]
    wp_auto
    iapply HΦ
    ipureintro; exact Herr
  · simp only [h0, decide_false]
    wp_auto
    iapply HΦ
    ipureintro; exact Herr

end proof

end EtcdGrove
end Perennial
