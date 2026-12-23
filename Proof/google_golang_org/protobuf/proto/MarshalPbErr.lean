/-
Proof of `Spec/google_golang_org/protobuf/proto/MarshalPbErr.lean` (#91, landing B): `modelOf`, then
`wp_modelMarshalErr_pb` (`PbMarshalErrWp.lean`); the empty-result branch is not taken (the error is not `nil`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalPbErr
public import Proof.google_golang_org.protobuf.proto.PbMarshalErrWp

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

theorem proto.MarshalPbErr.wp_proof : proto.MarshalPbErr.spec (GF := GF) (hG := hG) := by
  intro I hI refused he l c hr hs
  obtain ⟨hty, -⟩ := hI
  wp_start as #Hro
  ihave Hnil := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  ihave Hnilc := ownSliceCap_nil (V := w8) (GF := GF)
  wp_auto
  wp_apply (modelOf.wp_proofPb I hty l)
  wp_apply (wp_modelMarshalErr_pb I refused he _ rfl rfl l c slice.nil [] hr (by simpa using hs))
    $$ [$Hro $Hnil $Hnilc] as %out %err #Herr
  iunfold pbUtf8Err at Herr
  icases Herr with ⟨%e, %he, #He⟩
  subst he
  by_cases h0 : out.len = W64 0
  · simp only [h0, decide_true]
    wp_auto
    iapply HΦ
    iunfold pbUtf8Err
    iexists e
    iframe He
    itrivial
  · simp only [h0, decide_false]
    wp_auto
    iapply HΦ
    iunfold pbUtf8Err
    iexists e
    iframe He
    itrivial

end proof

end EtcdGrove
end Perennial
