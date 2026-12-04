/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DowngradeRequest__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`downgradeReqDecodeC_uf`), so the decoded message is the owned one (`downgradeReqDecSt_own`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest__PbModelDecode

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

theorem DowngradeRequest.PbModelUnmarshal.wp_proof
    (wp_Decode : DowngradeRequest.PbModelDecode.spec (GF := GF) (hG := hG)) :
    DowngradeRequest.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold downgradeReqAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : downgradeReqDecSt (GF := GF) l downgradeReqEmpty $$ [Hl]
  · unfold downgradeReqDecSt
    iexists _
    iframe Hl
    simp only [downgradeReqEmpty]
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l downgradeReqEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : downgradeReqDecodeInto downgradeReqEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show downgradeReqDecodeC bs = none from hd]
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply downgradeReqDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire downgradeReqSchema c'.uf := (downgradeReqDecodeC_valid hd).1
    wp_auto
    iapply HΦ
    rw [show downgradeReqDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply downgradeReqDecSt_own l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial
