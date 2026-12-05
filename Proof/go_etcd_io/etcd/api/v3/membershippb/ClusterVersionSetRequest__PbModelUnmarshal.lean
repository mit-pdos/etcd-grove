/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/ClusterVersionSetRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`clusterVersionSetReqDecodeC_uf`), so the decoded message is the owned one (`clusterVersionSetReqDecSt_own`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.membershippb.ClusterVersionSetRequest__PbModelDecode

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

theorem ClusterVersionSetRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : ClusterVersionSetRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    ClusterVersionSetRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold clusterVersionSetReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : clusterVersionSetReqDecSt (GF := GF) l clusterVersionSetReqEmpty $$ [Hl]
  · unfold clusterVersionSetReqDecSt
    iexists _
    iframe Hl
    simp only [clusterVersionSetReqEmpty]
    isplitr
    · ipureintro; exact rfl
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l clusterVersionSetReqEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : clusterVersionSetReqDecodeInto clusterVersionSetReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show clusterVersionSetReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply clusterVersionSetReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire clusterVersionSetReqSchema c'.uf := (clusterVersionSetReqDecodeC_valid hd).1
    wp_auto
    iapply HΦ
    rw [show clusterVersionSetReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply clusterVersionSetReqDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial
