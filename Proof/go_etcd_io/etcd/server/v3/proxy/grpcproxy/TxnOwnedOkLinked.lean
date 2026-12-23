/- The proxy keeps a mutable transaction tree after unmarshal. It can still
freeze the children to obtain the ordinary owned message for sending. -/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestCodecOkLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnCodec
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnOwnedMethodsLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] [models_lab.pbcodec.Assumptions]

theorem proxyC_ownedOk : PbOwnedOk (proxyC (GF := GF)) proxyO := by
  obtain ⟨_, hblank, hany, hfresh, huf, hsize, hcached, happend, hinit, hnil, _, hreset⟩ :=
    pbTxnReqC_ownedOk_linked (GF := GF)
  refine ⟨?_, hblank, hany, hfresh, huf, hsize, hcached, happend, hinit, hnil, ?_, hreset⟩
  · intro l (t : TxnReqC) E
    rw [proxyC_decC l t, show (proxyO (GF := GF)).ownC = txnReqOwnC from rfl]
    iintro ⟨Hst, %hu⟩
    imod (txnReqDecSt_dec l t hu E) $$ Hst with Hdec
    imodintro
    iapply txnReqDecC_own l t $$ Hdec
  · intro b bs dq l
    simp only [show (proxyO (GF := GF)).anyC = txnReqAny from rfl,
      show (proxyC (GF := GF)).data.ty = etcdserverpb.TxnRequest.ty from rfl]
    wp_start_folded as ⟨Hany, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (TxnRequest.PbModelUnmarshal.wp_proofProxy l b dq bs) $$ [$Hany $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    have hrt := txnReqDecodeC_of_enc bs hbl
    cases hc : txnReqDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨⟨%e, %herr, -⟩, Hany⟩
      isplitr
      · ipureintro
        rintro ⟨t, hm, hu, he⟩
        rw [hrt t hm hu he] at hc
        cases hc
      isplitr
      · iintro %h
        subst herr
        simp [interface.mkOk] at h
      · iintro %_
        iexact Hany
    | some t =>
      simp only
      icases Hr with ⟨%herr, Hst⟩
      isplitr
      · ipureintro; intro _; exact herr
      isplitl [Hst]
      · iintro %_
        iexists t
        isplitl [Hst]
        · rw [proxyC_decC l t]
          iframe Hst
          ipureintro; exact txnReqDecodeC_valid hc
        ipureintro
        refine ⟨hc, ?_, txnReqDecodeC_valid hc, ?_⟩
        · have := txnReqDecodeC_size hc
          show txnReqSize t ≤ 2 * bs.length
          omega
        · intro t₀ hm hu he
          rw [hrt t₀ hm hu he] at hc
          cases hc; rfl
      · iintro %h; exact absurd herr h


end Perennial.EtcdGrove.grpcproxy
