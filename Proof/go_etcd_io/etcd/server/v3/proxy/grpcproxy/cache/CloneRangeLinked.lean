/- A specialized clone law for proxy reads. At the end of PbModelMergeFrom
the clone still owns the backing arrays in full. Bound the encoding before
converting to the ordinary decoded request contract. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.cloneRange
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.KeySize
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequestCodecOkLinked
public import Proof.google_golang_org.protobuf.proto.PbCodecOkWp

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

private theorem cache.RangeRequest.PbModelClone.wp_proofProxy (l : Loc) (c : RangeReqC) :
    {{ rangeReqRoC (GF := GF) l c }}
      (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeRequest.ty @!! go!"PbModelClone")) (Val #()))
    {{ (l' : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l');
        rangeReqDecC l' c ∗ ⌜rangeReqSize {c with serializable := true} < 2 ^ 48⌝ }} := by
  wp_start as #Hro
  ihave %H : ⌜l ≠ null ∧ ufWire rangeReqSchema c.uf⌝ $$ [Hro]
  · iunfold rangeReqRoC at Hro
    icases Hro with ⟨%Hl, -, -, %Hu⟩
    ipureintro
    exact ⟨Hl, Hu⟩
  obtain ⟨hn, hu⟩ := H
  wp_auto
  wp_if_destruct
  · contradiction
  ihave Hst : rangeReqDecSt (GF := GF) «$r0_ptr» rangeReqEmpty $$ [«$r0»]
  · unfold rangeReqDecSt
    iexists _
    iframe «$r0»
    simp only [rangeReqEmpty]
    isplitr
    · iapply bytesNilOwn_nil
    isplitr
    · iapply bytesNilOwn_nil
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    isplitr
    · iapply ownSlice_nil
    · iapply ownSliceCap_nil
  wp_apply +noauto (RangeRequest.PbModelMergeFrom.wp_proof «$r0_ptr» rangeReqEmpty l c)
    $$ [Hst] as Hst
  · iframe
    iright
    iexact Hro
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn), rangeReqMergeC_empty]
  ihave %hs := cache.rangeReqDecSt_size _ _ true $$ Hst
  wp_auto
  iapply HΦ
  isplitl
  · iapply rangeReqDecSt_dec _ c hu
    iexact Hst
  ipureintro
  exact hs

theorem cache.Clone.wp_proofRange : cache.cloneRange.spec (GF := GF) := by
  intro q r
  obtain ⟨hty, htyM, -⟩ := pbRangeReqC_codecOk_linked (GF := GF)
  wp_start as #Hro
  wp_auto
  have hm := modelOf.wp_proofPb (pbRangeReqC (GF := GF)) hty q
  simp only [pbRangeReqC_ty] at hm htyM
  wp_apply hm
  wp_apply (cache.RangeRequest.PbModelClone.wp_proofProxy q r) $$ [$Hro] as %l' Hc
  simp only [htyM, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexact Hc

end Perennial.EtcdGrove.grpcproxy
