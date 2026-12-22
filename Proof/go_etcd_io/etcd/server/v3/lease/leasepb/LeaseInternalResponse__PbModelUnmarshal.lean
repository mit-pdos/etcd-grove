/-
The proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasepb/LeaseInternalResponse__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`leaseIntRespDecodeC_valid`), so the decoded message, its sub-messages frozen (`leaseIntRespDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

set_option goose.wp.extras true

/-- **`specDec`**: the reset, then the decode. -/
theorem LeaseInternalResponse.PbModelUnmarshal.wp_proofDec
    (wp_Decode : LeaseInternalResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    LeaseInternalResponse.PbModelUnmarshal.specDec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold leaseIntRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : leaseIntRespDecSt (GF := GF) l leaseIntRespEmpty $$ [Hl]
  · unfold leaseIntRespDecSt
    iexists _
    iframe Hl
    simp only [leaseIntRespEmpty, optTtlRespDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l leaseIntRespEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : leaseIntRespDecodeInto leaseIntRespEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show leaseIntRespDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply leaseIntRespDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : leaseIntRespUfValid c' := leaseIntRespDecodeC_valid hd
    wp_auto
    iapply HΦ
    rw [show leaseIntRespDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iframe Hst
    ipureintro; exact huf

/-- `spec`: `specDec`, its message frozen (`leaseIntRespDecSt_freeze`). -/
theorem LeaseInternalResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : LeaseInternalResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    LeaseInternalResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  iintro %Φ Hpre HΦ
  iapply wp_fupd
  iapply (LeaseInternalResponse.PbModelUnmarshal.wp_proofDec wp_Decode l b dq bs) $$ Hpre
  inext
  iintro %err ⟨Hb, Hr⟩
  cases hc : leaseIntRespDecodeC bs with
  | none =>
    simp only
    imodintro
    iapply HΦ
    iframe Hb
    iexact Hr
  | some c =>
    simp only
    icases Hr with ⟨%He, Hst, %Hu⟩
    imod (leaseIntRespDecSt_freeze l c Hu ⊤) $$ Hst with Hst
    imodintro
    iapply HΦ
    iframe Hb Hst
    ipureintro; exact He

end proof

end EtcdGrove
end Perennial
