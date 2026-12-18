/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalKeepAliveResp.lean`: as `UnmarshalIRR.lean`,
`Unmarshal` is the default options' `modelUnmarshal`, so `modelOf(m).PbModelUnmarshal(b)`; a failure's error is
the fresh `*pbcodec.Error` (`LeaseKeepAliveResponse.PbModelUnmarshal.spec`), kept for good so that its `Error()`
(`models_lab.pbcodec.Error.Error.spec`) can run on every call (`errOk`); a leaf pointer error without `Is`
(`proto.pbcodecError_methods`), of another type than `*errors.errorString` (`errTreeNot_leaf`,
`errTreeTerm_leaf`).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalKeepAliveResp
public import Spec.google_golang_org.protobuf.proto.modelOfTyped
public import Proof.google_golang_org.protobuf.proto.MarshalIRRCore
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [models_lab.pbcodec.Assumptions]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

theorem proto.UnmarshalKeepAliveResp.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseKeepAliveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Error : models_lab.pbcodec.Error.Error.spec (GF := GF) (hG := hG)) :
    proto.UnmarshalKeepAliveResp.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType etcdserverpb.LeaseKeepAliveResponse.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro b bs dq l
  simp only [pbLeaseKeepAliveRespC_blank]
  wp_start as ⟨Hb, Hl⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  ihave Hl : leaseKeepAliveRespAny (GF := GF) l $$ [Hl]
  · iunfold leaseKeepAliveRespAny; iexists _; iexact Hl
  wp_apply +noauto (wp_Unmarshal l b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
  cases hc : leaseKeepAliveRespDecodeC bs with
  | none =>
    simp only
    icases Hr with ⟨⟨%e, %Herr, He⟩, -⟩
    subst Herr
    ipersist He
    wp_auto
    iapply HΦ
    iframe Hb
    iright
    obtain ⟨hleaf, hIs, -, -, hF, hE⟩ := proto.pbcodecError_methods (v := #e)
    have hp : _root_.Perennial.errors.IsPointerError
        ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #e⟩ := ⟨_, _, rfl, rfl⟩
    have hIs' : methodSet (go.GoType.PointerType models_lab.pbcodec.Error.ty) !! go!"Is" ≠
        some (go.Signature [go.error] false [go.bool]) := by simp [hIs]
    have hne : ∀ x : Loc, interface.ok ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #e⟩ ≠
        interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x := by
      intro x h
      unfold interface.mkOk at h
      injection h with h
      injection h with h
      unfold models_lab.pbcodec.Error.ty _root_.Perennial.errors.errorString.ty at h
      simp at h
    iexists ⟨go.GoType.PointerType models_lab.pbcodec.Error.ty, #e⟩
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iunfold errOk
      isplitr
      · ipureintro; exact ⟨hF, hE⟩
      iintro !> %Φ HΦ'
      iapply wp_Error e _ $$ He
      inext
      iintro -
      iapply HΦ'
    isplitr
    · iapply (errTreeTerm_leaf _ hp hleaf hIs')
    iintro !> %x
    iapply (errTreeNot_leaf _ _ hp hleaf hIs' (hne x))
  | some c =>
    simp only
    icases Hr with ⟨%Herr, Hm⟩
    wp_auto
    iapply HΦ
    iframe Hb
    ileft
    isplitr
    · ipureintro; exact Herr
    iunfold leaseKeepAliveRespOwnC at Hm
    iunfold leaseKeepAliveRespOwnP at Hm
    icases Hm with ⟨%sc, %ph, %v, Hl, -⟩
    iexists v; iexact Hl

end proof

end EtcdGrove
end Perennial
