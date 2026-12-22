/-
The proof of `Spec/google_golang_org/protobuf/proto/UnmarshalLeaseIntResp.lean`, as `UnmarshalIRR.lean`: `Unmarshal` is
the default options' `modelUnmarshal`, so `modelOf(m).PbModelUnmarshal(b)`, at its decoding-state form (`specDec`).
-/
module

public import Spec.google_golang_org.protobuf.proto.UnmarshalLeaseIntResp
public import Spec.google_golang_org.protobuf.proto.modelOfTyped

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.lease EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

theorem proto.UnmarshalLeaseIntResp.wp_proof
    (wp_modelOf : proto.modelOfTyped.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : LeaseInternalResponse.PbModelUnmarshal.specDec (GF := GF) (hG := hG)) :
    proto.UnmarshalLeaseIntResp.spec (GF := GF) (hG := hG) := by
  have hT : go.typeSetContains (go.GoType.PointerType leasepb.LeaseInternalResponse.ty)
      google_golang_org.protobuf.proto.pbModelMessage.ty = true := by go_type_set
  intro b bs dq l x
  wp_start as ⟨Hb, Hl⟩
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_apply (wp_modelOf _ _ hT)
  ihave Hl : leaseIntRespAny (GF := GF) l $$ [Hl]
  · iunfold leaseIntRespAny; iexists x; iexact Hl
  wp_apply +noauto (wp_Unmarshal l b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
  cases hc : leaseIntRespDecodeC bs with
  | none =>
    simp only
    icases Hr with ⟨⟨%e, %Herr, -⟩, Hl⟩
    iunfold leaseIntRespAny at Hl
    icases Hl with ⟨%v, Hl⟩
    wp_auto
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro; subst Herr; nofun
    iexists v; iexact Hl
  | some c =>
    simp only
    icases Hr with ⟨%Herr, Hst, %Hu⟩
    wp_auto
    iapply HΦ
    iframe
    ipureintro; first | exact ⟨Herr, Hu⟩ | exact Herr

end proof

end EtcdGrove
end Perennial
