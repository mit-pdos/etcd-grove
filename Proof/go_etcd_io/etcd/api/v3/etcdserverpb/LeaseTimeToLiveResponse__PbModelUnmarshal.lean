/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseTimeToLiveResponse__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`leaseTTLRespDecodeC_valid`), so the decoded message, its sub-messages frozen (`leaseTTLRespDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveResponse__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

set_option goose.wp.extras true

theorem LeaseTimeToLiveResponse.PbModelUnmarshal.wp_proof
    (wp_Decode : LeaseTimeToLiveResponse.PbModelDecode.spec (GF := GF) (hG := hG)) :
    LeaseTimeToLiveResponse.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold leaseTTLRespAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : leaseTTLRespDecSt (GF := GF) l leaseTTLRespEmpty $$ [Hl]
  · unfold leaseTTLRespDecSt
    iexists _
    iframe Hl
    simp only [leaseTTLRespEmpty, optHdrDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl⟩
    isplitr
    · iexists []
      isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_nil
      unfold keysOwn
      iapply BigSepL2.bigSepL2_nil.2; itrivial
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l leaseTTLRespEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : leaseTTLRespDecodeInto leaseTTLRespEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show leaseTTLRespDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply leaseTTLRespDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : leaseTTLRespUfValid c' := leaseTTLRespDecodeC_valid hd
    imod (leaseTTLRespDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show leaseTTLRespDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial
