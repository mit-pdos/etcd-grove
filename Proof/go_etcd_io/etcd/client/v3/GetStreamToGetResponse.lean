/-
Proof of `Spec/go_etcd_io/etcd/client/v3/GetStreamToGetResponse.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.GetStreamToGetResponse
public import Spec.go_etcd_io.etcd.client.v3.RangeStreamResponse__Err
public import Spec.github_com.golang.protobuf.proto.Merge

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

set_option goose.wp.extras true

theorem GetStreamToGetResponse.wp_proof
    (wp_Err : RangeStreamResponse.Err.spec (GF := GF) (hG := hG))
    (wp_Merge : proto.Merge.spec (GF := GF) (hG := hG))
    (hM : PbMergeOk (EtcdPb.pbRangeRespC (GF := GF)) EtcdPb.pbRangeRespMerge) :
    GetStreamToGetResponse.spec (GF := GF) (hG := hG) := by
  intro γ ch F R
  wp_start as ⟨#Hsp, Hcons⟩
  wp_auto
  ihave Hd := EtcdPb.rangeRespDecSt_empty «$r0_ptr» $$ «$r0»
  ihave IH : iprop(∃ (vs : List go_etcd_io.etcd.client.v3.RangeStreamResponse) (cs : List EtcdPb.RangeRespC),
      "Hcons" ∷ spscConsumer γ vs ∗
      "Hd" ∷ EtcdPb.rangeRespDecSt «$r0_ptr» (cs.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty) ∗
      "HF" ∷ ([∗list] j ↦ c ∈ cs, F (j : Int) c) ∗
      "%Hlen" ∷ ⌜vs.length = cs.length⌝ ∗
      "Hres0" ∷ «$res0_ptr» ↦ zero_val Loc ∗ "Hres1" ∷ «$res1_ptr» ↦ GoInterface.nil ∗
      "Hresp" ∷ resp_ptr ↦ «$r0_ptr») $$ [Hcons Hd «$res0» «$res1» resp]
  · iexists [], []
    simp only [named, List.foldl_nil, List.length_nil]
    iframe
    iapply BigSepL.bigSepL_nil.2; itrivial
  wp_for IH
  try simp only [eq_self_iff_true, _root_.decide_true, ↓reduceIte]
  (try wp_auto)
  wp_bind (App (Val (chan.receive _)) _)
  wp_apply (wp_spsc_receive γ ch (rangeStreamElem F) R vs) $$ [$Hsp $Hcons] as %v %ok Hr
  cases ok
  · -- the channel closed: every chunk merged
    simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hr with ⟨HR, %Hz⟩
    wp_auto
    wp_for_post
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists vs, cs
    iframe
    ipureintro; exact Hlen
  · simp only [↓reduceIte]
    icases Hr with ⟨Hp, Hcons⟩
    wp_auto
    iStructNamed «r»
    wp_apply (wp_Err r_ptr v.closeErr' (DFrac.own 1)) $$ [$closeErr] as closeErr
    iunfold rangeStreamElem at Hp
    icases Hp with (⟨%Hnil, %c, #Hro, HFc⟩ | %Hne)
    · -- a chunk: merged
      rw [Hnil]
      wp_auto
      have hmsg : go.typeSetContains (go.GoType.PointerType (EtcdPb.pbRangeRespC (GF := GF)).data.ty)
          google_golang_org.protobuf.reflect.protoreflect.ProtoMessage.ty = true := by
        simp only [EtcdPb.pbRangeRespC_ty]; go_type_set
      generalize hacc : List.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty cs = acc
      have h := wp_Merge EtcdPb.pbRangeRespC EtcdPb.pbRangeRespMerge hM hmsg «$r0_ptr» acc v.RangeResponse' c
      simp only [EtcdPb.pbRangeRespC_ty, EtcdPb.pbRangeRespC_roC, EtcdPb.pbRangeRespMerge_dst,
        EtcdPb.pbRangeRespMerge_merge] at h
      wp_apply h $$ [$Hd $Hro] as Hd
      wp_for_post
      iframe HΦ
      iexists vs ++ [v], cs ++ [c]
      have hf : List.foldl EtcdPb.rangeRespMergeC EtcdPb.rangeRespEmpty (cs ++ [c]) =
          EtcdPb.rangeRespMergeC acc c := by
        rw [List.foldl_append, hacc]; rfl
      rw [hf]
      simp only [named]
      iframe Hcons Hd Hres0 Hres1 Hresp
      isplitl [HF HFc]
      · iapply BigSepL.bigSepL_snoc.2
        iframe HF
        rw [← Hlen]
        iexact HFc
      ipureintro
      simp [Hlen]
    · -- the terminal error: returned
      obtain ⟨i, hi⟩ : ∃ i, v.closeErr' = GoInterface.ok i := by
        cases h : v.closeErr' with
        | nil => exact absurd h Hne
        | ok i => exact ⟨i, rfl⟩
      rw [hi]
      wp_auto
      wp_for_post
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iexists vs, v
      iframe Hcons
      ipureintro
      exact ⟨hi.symm, hi ▸ Hne⟩

end proof

end EtcdGrove
end Perennial
