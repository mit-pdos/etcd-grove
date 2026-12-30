/-
The proof of `Spec/go_etcd_io/etcd/api/v3/mvccpb/KeyValue__PbModelUnmarshal.lean`: the reset,
then `PbModelDecode` at depth 10000 from the empty message; its content's unknown fields are valid
(`kvDecodeC_uf`), so the decoded message is the owned one (`kvDecSt_decC`).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelDecode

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
variable [package_sem : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]

set_option goose.wp.extras true

theorem mvccpb.KeyValue.PbModelUnmarshal.wp_proof
    (wp_Decode : mvccpb.KeyValue.PbModelDecode.spec (GF := GF) (hG := hG)) :
    mvccpb.KeyValue.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  iunfold kvAny at Hl
  icases Hl with ⟨%v, Hl⟩
  wp_auto
  ihave Hst : kvDecSt (GF := GF) l kvEmpty $$ [Hl]
  · unfold kvDecSt
    iexists _
    iframe Hl
    simp only [kvEmpty]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSlice_nil
    isplitr
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    · iapply ownSliceCap_nil
  wp_apply (wp_Decode l kvEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : kvDecodeInto kvEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    simp only
    iframe Hb
    isplitl [He]
    · iexists e
      iframe He
      ipureintro
      rfl
    · iapply kvDecSt_any; iexact Hst
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire kvSchema c'.uf := kvDecodeInto_uf ufWire.nil hd
    wp_auto
    iapply HΦ
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply kvDecSt_decC l c' huf
    iexact Hst

end proof

end EtcdGrove
end Perennial
