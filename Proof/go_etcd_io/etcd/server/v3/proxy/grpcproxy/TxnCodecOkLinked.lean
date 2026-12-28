/- Preserve ownership of the decoded transaction tree through unmarshal
and clone. All send-side methods use the ordinary transaction codec. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCodec
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnOwnedMethodsLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestCodecOkLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 200000

/-- The proxy receives the decoder's original mutable tree and the
unknown-field validity proof for every nested message. -/
theorem proxyC_codecOk_linked : PbCodecOk (proxyC (GF := GF)) := by
  obtain ⟨hmodel, hmsg, fresh, hfresh, hsize, hinit, hnil, -⟩ :=
    pbTxnReqC_codecOk_linked (GF := GF)
  refine ⟨hmodel, hmsg, fresh, hfresh, hsize, hinit, hnil, ?_, ?_⟩
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    ihave Hany : txnReqAny (GF := GF) l $$ [Hl]
    · unfold txnReqAny
      iexists (zero_val etcdserverpb.TxnRequest)
      iExactEq Hl; rfl
    wp_apply (TxnRequest.PbModelUnmarshal.wp_proofProxy l b dq bs)
      $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt := txnReqDecodeC_of_enc bs hbl
    cases hc : txnReqDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %Herr, -⟩, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, hm, hu, he⟩
        rw [hrt c₀ hm hu he] at hc
        cases hc
      · iintro %h
        subst Herr
        simp [interface.mkOk] at h
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      have hu := txnReqDecodeC_valid hc
      simp only [proxyC_decC]
      iframe Hm %hu
      ipureintro
      refine ⟨hc, ?_, hu, ?_⟩
      · have := txnReqDecodeC_size hc
        show txnReqSize c ≤ 2 * bs.length
        omega
      · intro c₀ hm hu₀ he
        rw [hrt c₀ hm hu₀ he] at hc
        cases hc; rfl
  · intro l (c : TxnReqC)
    have hro : (proxyC (GF := GF)).data.roC = txnReqRoC := rfl
    have hty : (proxyC (GF := GF)).data.ty = etcdserverpb.TxnRequest.ty := rfl
    simp only [hro, hty]
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null⌝ $$ [Hro]
    · rw [txnReqRoC_eq]
      icases Hro with ⟨%Hl, -⟩
      ipureintro; exact Hl
    ihave %Hu := txnReqRoC_valid l c $$ Hro
    wp_apply (TxnRequest.PbModelClone.wp_proofProxy l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    simp only [proxyC_decC]
    iframe Hown %Hu
    ipureintro
    exact ⟨rfl, Hu, fun _ => rfl⟩


end Perennial.EtcdGrove.grpcproxy
