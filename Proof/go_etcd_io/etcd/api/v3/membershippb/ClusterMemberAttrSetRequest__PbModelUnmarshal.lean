/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterMemberAttrSetRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`clusterMemberAttrSetReqDecodeC_valid`), so the decoded message, its sub-messages frozen (`clusterMemberAttrSetReqDecSt_freeze`), is the
owned one.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterMemberAttrSetRequest__PbModelDecode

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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]

set_option goose.wp.extras true

theorem ClusterMemberAttrSetRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : ClusterMemberAttrSetRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    ClusterMemberAttrSetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold clusterMemberAttrSetReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : clusterMemberAttrSetReqDecSt (GF := GF) l clusterMemberAttrSetReqEmpty $$ [Hl]
  · unfold clusterMemberAttrSetReqDecSt
    iexists _
    iframe Hl
    simp only [clusterMemberAttrSetReqEmpty, optAttributesDec]
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l clusterMemberAttrSetReqEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : clusterMemberAttrSetReqDecodeInto clusterMemberAttrSetReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show clusterMemberAttrSetReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply clusterMemberAttrSetReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : clusterMemberAttrSetReqUfValid c' := (clusterMemberAttrSetReqDecodeC_valid hd).1
    imod (clusterMemberAttrSetReqDecSt_freeze l c' huf ⊤) $$ Hst with Hst
    wp_auto
    iapply HΦ
    rw [show clusterMemberAttrSetReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iexact Hst

end proof

end EtcdGrove
end Perennial
