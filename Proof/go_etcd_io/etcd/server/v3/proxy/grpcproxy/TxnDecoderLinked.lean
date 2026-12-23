module
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnFrozen
public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodecOkLinked
public import Proof.go_etcd_io.etcd.client.v3.TxnIfaceU
public import Proof.google_golang_org.protobuf.proto.UnmarshalPb

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.grpcproxy

open Iris Iris.BI Iris.ProofMode EtcdPb

/-- The concrete protobuf decoder recovers the exact content of a client encoding.
The restriction on unknown fields comes from the encoding relation. -/
theorem txnReqEncU_decoded {m : TxnModel} {bs : List w8} (he : txnReqEncU m bs) :
    ∃ c : TxnReqC, txnReqDecodeC bs = some c ∧ txnReqToM c = m ∧
      txnReqUfNil c ∧ txnReqOkM c ∧ txnReqDepth c ≤ pbRecursionLimit ∧ txnWireLen m < grpcMsgMax := by
  obtain ⟨c, rfl, ⟨hd, hu, hok, hw⟩, rfl⟩ := he
  have hs := txnReqSize_le_wire c hu hok hw
  unfold grpcMsgMax at hw
  exact ⟨c, txnReqDecodeC_enc c (txnReqUfOk_of_nil hu) (by omega) hd, rfl, hu, hok, hd, hw⟩

theorem txnReqEncU_wire {m : TxnModel} {bs : List w8} {c : TxnReqC}
    (he : txnReqEncU m bs) (hd : txnReqDecodeC bs = some c) :
    txnReqUfNil c ∧ txnWireOk c ∧ (txnWire c).toModel = m := by
  obtain ⟨c', hd', hm, hu, hok, -⟩ := txnReqEncU_decoded he
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  exact ⟨hu, txnWireOk_of_valid _ hok hu, (txnWire_toModel _).trans hm⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The U model with the decoder's empty unknown fields retained. -/
def txnReqRecv (l : Loc) (m : TxnModel) : IProp GF :=
  iprop(∃ c : TxnReqC, txnReqRoC l c ∗ ⌜txnReqToM c = m ∧ txnReqUfNil c ∧
    txnReqOkM c ∧ txnReqDepth c ≤ pbRecursionLimit ∧ txnWireLen m < grpcMsgMax⌝)

instance txnReqRecv_persistent (l : Loc) (m : TxnModel) : Persistent (txnReqRecv (GF := GF) l m) := by
  unfold txnReqRecv; infer_instance

theorem txnReqRecv_recvU (l : Loc) (m : TxnModel) :
    txnReqRecv (GF := GF) l m ⊢ txnReqRecvU l m := by
  unfold txnReqRecv txnReqRecvU
  simp only [pbTxnReqC_roC]
  iintro ⟨%c, #H, %h⟩
  iexists c
  iframe H
  ipureintro
  exact ⟨h.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩

theorem txnReqDecSt_recv (l : Loc) {m : TxnModel} {bs : List w8} {c : TxnReqC}
    (he : txnReqEncU m bs) (hd : txnReqDecodeC bs = some c) (E : CoPset) :
    txnReqDecSt (GF := GF) l c ⊢ |={E}=> txnReqRecv l m := by
  obtain ⟨c', hd', h⟩ := txnReqEncU_decoded he
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  iintro H
  imod txnReqDecSt_freeze l c' (txnReqDecodeC_valid hd') E $$ H with Ho
  have hf : txnReqOwnC (GF := GF) l c' ⊢ |={E}=> txnReqRoC l c' := txnReqOwnC_freeze l c' E
  imod hf $$ Ho with Hr
  imodintro
  unfold txnReqRecv
  iexists c'
  iframe Hr
  ipureintro; exact h

variable [go_etcd_io.etcd.client.v3.Assumptions]

theorem txnReqRecv_txnAt (l : Loc) (m : TxnModel) :
    txnReqRecv (GF := GF) l m ⊢ ∃ c : TxnReqC,
      ⌜txnWireOk c ∧ (txnWire c).toModel = m ∧ txnReqDepth c ≤ pbRecursionLimit⌝ ∗
      txnAt (txnReqDepth c) l (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps := by
  unfold txnReqRecv
  iintro ⟨%c, #H, %h⟩
  obtain ⟨hm, hu, hok, hd, -⟩ := h
  have hw := txnWireOk_of_valid c hok hu
  iexists c
  isplitl []
  · ipureintro; exact ⟨hw, (txnWire_toModel c).trans hm, hd⟩
  iapply txnReqRoC_txnAt l c hw
  iexact H

def proxyTxnRequest : ProtoMsg GF :=
  { pbTxnRequestU with recv := txnReqRecv, recv_persistent := fun l m => txnReqRecv_persistent l m }

theorem proxyTxnRequest_codecAt :
    (proxyTxnRequest (GF := GF)).CodecAtE txnReqEncU pbTxnReqC pbTxnReqO txnReqToM := by
  obtain ⟨ht, hs, hsend, hb, ho, -⟩ :=
    pbTxnRequestU_codecAt (GF := GF) (fun l c => txnReqOwnC_freeze l c ⊤)
  refine ⟨ht, hs, hsend, hb, ho, ?_⟩
  intro l c _ huniq henc
  obtain ⟨c', _, ⟨hd, hu, hok, hw⟩, heq⟩ := henc
  have hcc : c' = c := huniq c' hd ((pbTxnReqC_ufValid c').2 (txnReqUfOk_of_nil hu)) heq.symm
  subst hcc
  change txnReqOwnC l c' ⊢ |={⊤}=> iprop(txnReqRecv l (txnReqToM c') ∗ True)
  have hf : txnReqOwnC (GF := GF) l c' ⊢ |={⊤}=> txnReqRoC l c' := txnReqOwnC_freeze l c' ⊤
  iintro H
  imod hf $$ H with Hr
  imodintro
  isplitl
  · unfold txnReqRecv
    iexists c'
    iframe Hr
    ipureintro; exact ⟨rfl, hu, hok, hd, hw⟩
  · ipureintro; trivial

theorem proxyTxnRequest_sendMarshals :
    (proxyTxnRequest (GF := GF)).SendMarshalsW (fun m => m) txnReqEncU pbTxnReqC pbTxnReqO txnReqToM :=
  pbTxnRequestU_sendMarshals

theorem proxyTxnRequest_codecOkE [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
    [models_lab.pbcodec.Assumptions] :
    (proxyTxnRequest (GF := GF)).CodecOkE txnReqEncU :=
  ProtoMsg.codecOkE_of pbTxnReqC_codecOk_linked pbTxnReqC_ownedOk_linked proxyTxnRequest_codecAt

theorem registered_send_content (l : Loc) (m : TxnModel) (hw : txnWireLen m < grpcMsgMax) :
    (pbTxnRequest (GF := GF)).send l m ⊢ |={⊤}=> ∃ c : TxnReqC, txnReqOwnC l c ∗
      ⌜txnReqEncU m (txnReqEnc c) ∧ txnReqDecodeC (txnReqEnc c) = some c ∧
        txnReqUfNil c ∧ txnWireOk c ∧ (txnWire c).toModel = m⌝ := by
  iintro H
  imod pbTxnRequest_send_U l m hw $$ H with H
  rw [pbTxnRequestU_send]
  iunfold txnReqSendU at H
  simp only [pbTxnReqO_ownC_eq]
  icases H with ⟨%c, Ho, %h⟩
  obtain ⟨rfl, hu, hok, hw', hd⟩ := h
  imodintro
  have hs := txnReqSize_le_wire c hu hok hw'
  unfold grpcMsgMax at hw
  iexists c
  isplitl [Ho]
  · iexact Ho
  ipureintro
  exact ⟨⟨c, rfl, ⟨hd, hu, hok, hw'⟩, rfl⟩,
    txnReqDecodeC_enc c (txnReqUfOk_of_nil hu) (by omega) hd, hu,
    txnWireOk_of_valid c hok hu, txnWire_toModel c⟩

omit [go_etcd_io.etcd.client.v3.Assumptions] in
open Iris.ProgramLogic Iris.Std go_etcd_io.etcd.api.v3 in
theorem wp_txnReqUnmarshal [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
    [models_lab.pbcodec.Assumptions] (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8)
    (m : TxnModel) (he : txnReqEncU m bs) :
    {{ txnReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelUnmarshal"))
        (Val #b))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗ ⌜err = GoInterface.nil⌝ ∗ txnReqRecv l m }} := by
  obtain ⟨c, hd, hc⟩ := txnReqEncU_decoded he
  wp_start_folded as ⟨Hl, Hb⟩
  iapply wp_fupd
  wp_apply (TxnRequest.wp_PbModelUnmarshal l b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, H⟩
  rw [hd]
  simp only
  icases H with ⟨%herr, Ho⟩
  have hf : txnReqOwnC (GF := GF) l c ⊢ |={⊤}=> txnReqRoC l c := txnReqOwnC_freeze l c ⊤
  imod hf $$ Ho with Hr
  imodintro
  iapply HΦ
  iframe Hb
  isplitl []
  · ipureintro; exact herr
  unfold txnReqRecv
  iexists c
  iframe Hr
  ipureintro; exact hc

/- A client encoding decoded through proto.Unmarshal retains every modelled field.
Index the postcondition by the decoder content to avoid losing a put's PrevKv bit. -/
open Iris.ProgramLogic Iris.Std go_etcd_io.etcd.api.v3 in
theorem wp_proto_Unmarshal_txnAt [go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
    [models_lab.pbcodec.Assumptions] [google_golang_org.protobuf.proto.Assumptions]
    (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8) (m : TxnModel) (c : TxnReqC)
    (he : txnReqEncU m bs) (hd : txnReqDecodeC bs = some c) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
        l ↦ (zero_val etcdserverpb.TxnRequest) }}
      (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
        (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l)))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
        ⌜err = GoInterface.nil ∧ txnReqUfNil c ∧ txnWireOk c ∧ (txnWire c).toModel = m⌝ ∗
        txnReqRoC l c ∗
        txnAt (txnReqDepth c) l (txnWire c).cmps (txnWire c).thenOps (txnWire c).elseOps }} := by
  have hfacts := txnReqEncU_wire he hd
  obtain ⟨c', _, ⟨hdepth, hu, hok, hw⟩, hbs⟩ := he
  have hvalid : (pbTxnReqC (GF := GF)).data.ufValid c' :=
    (pbTxnReqC_ufValid c').2 (txnReqUfOk_of_nil hu)
  wp_start_folded as ⟨Hb, Hl⟩
  iapply wp_fupd
  have wpU := proto.UnmarshalPb.wp_proof (GF := GF) pbTxnReqC pbTxnReqC_codecOk_linked b bs dq l
  simp only [pbTxnReqC_ty, pbTxnReqC_blank] at wpU
  wp_apply wpU $$ [$Hb $Hl] as %err ⟨Hb, %Herr, Hdec⟩
  have herr := Herr ⟨c', hdepth, hvalid, hbs⟩
  ihave ⟨%d, Ho, %h⟩ := Hdec $$ %herr
  have hdc : txnReqDecodeC bs = some d := h.1
  have heq : d = c := Option.some.inj (hdc.symm.trans hd)
  subst d
  have hf : txnReqOwnC (GF := GF) l c ⊢ |={⊤}=> txnReqRoC l c := txnReqOwnC_freeze l c ⊤
  imod hf $$ Ho with #Hr
  imodintro
  iapply HΦ
  iframe Hb Hr
  isplitl []
  · ipureintro; exact ⟨herr, hfacts⟩
  iapply txnReqRoC_txnAt l c hfacts.2.1; iexact Hr


end Perennial.EtcdGrove.grpcproxy
end
