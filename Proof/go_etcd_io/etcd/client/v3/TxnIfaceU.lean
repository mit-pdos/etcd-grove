/-
**`TxnIface.lean`'s laws, proved for the `Txn` models restated over protobuf's instances** (#81 step S-B for
Txn, worker-b57933be, 2026-12-05): the same statements over `pbTxnRequestU` (`TxnReqCodec.lean`) and
`pbTxnResponseU` (`TxnRespCodec.lean`). At the switch these proofs replace `TxnIface.lean`'s (the `U` suffixes
dropped). No proof here unfolds an old model's text:

- the producer builds the instance's owned message from the literal with frozen elements
  (`txnReqOwnC_intro`), its unknown fields `nil`; the bound and the depth come from the model
  (`txnReqDepth_le_model`);
- the request comes back as the instance's owned message, a points-to;
- the reader applies `txnRespMsgU_msg`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnIface
public import Proof.go_etcd_io.etcd.client.v3.TxnRespCodec
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestIntro

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The outer level of a content without unknown fields has none. -/
theorem txnReqUfNil_uf {c : TxnReqC} (h : txnReqUfNil c) : c.uf = [] := by
  rcases c with ⟨cs, ss, fs, uf⟩
  exact h (txnReqSchema, uf) (by simp [txnReqLevels])

/-! ## The request -/

theorem pbTxnRequestU_send_intro (inp : Loc) (req : etcdserverpb.TxnRequest) (t : TxnModel)
    (hu : req.unknownFields' = slice.nil)
    (hw : (pbTxnRequestU (GF := GF)).wireLen t < grpcMsgMax)
    (hd : txnModelDepth t ≤ pbRecursionLimit) :
    inp ↦ req ∗ txnReqFrozenAt req t ⊢ |={⊤}=> (pbTxnRequestU (GF := GF)).send inp t := by
  rw [pbTxnRequestU_send]
  unfold txnReqSendU txnReqFrozenAt
  iintro ⟨Hl, ⟨%c, %ps1, %ps2, %ps3, #H1, #Hc, #H2, #Hs, #H3, #Hf, %Hv⟩⟩
  obtain ⟨rfl, hn, hok⟩ := Hv
  have huf := txnReqUfNil_uf hn
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu, ← huf]
  imodintro
  iexists c
  isplitl [Hl Hu]
  · iapply (txnReqOwnC_intro inp req c ps1 ps2 ps3 DFrac.discard DFrac.discard DFrac.discard (DFrac.own 1)
      (by rw [huf]; exact ufWire_nil _))
    iframe Hl H1 Hc H2 Hs H3 Hf
    iexact Hu
  · ipureintro
    exact ⟨rfl, hn, hok, hw, Nat.le_trans (txnReqDepth_le_model c) hd⟩

/-- **The registered model's `send` is the restated one's** (old `send` ⊢ new `send`, given the bound
`grpcInvokerOk` asks next to it; true since the old `send` holds `txnReqFrozenAt`, ledger "S6T: the Txn
request model's `send` frozen"). With `pbTxnRequestU_sendMarshals`, the registered `wireLen` bounds the
encoding grpc's codec allocates. -/
theorem pbTxnRequest_send_U (inp : Loc) (t : TxnModel) (hw : txnWireLen t < grpcMsgMax) :
    (pbTxnRequest (GF := GF)).send inp t ⊢ |={⊤}=> (pbTxnRequestU (GF := GF)).send inp t := by
  simp only [pbTxnRequest]
  iintro ⟨%req, Hl, #Hf, %h⟩
  iapply (pbTxnRequestU_send_intro inp req t h.1 hw h.2)
  iframe Hl Hf

/-- **The registered `wireLen` bounds the size of every message the registered `send` holds** (each
reference counted): the request's frozen content `c` has `txnReqSize c ≤ txnWireLen t`
(`txnReqSize_le_wire`), and `txnReqSize` is the instance's size (`PbTxnRequestCodecOkLinked`). -/
theorem pbTxnRequest_send_size (inp : Loc) (t : TxnModel) (hw : txnWireLen t < grpcMsgMax) :
    (pbTxnRequest (GF := GF)).send inp t ⊢
      ∃ (req : etcdserverpb.TxnRequest) (c : TxnReqC) (ps1 ps2 ps3 : List Loc),
        inp ↦ req ∗ req.Compare' ↦*□ ps1 ∗ ([∗list] q;x ∈ ps1;c.compare, cmpRoC q x) ∗
        req.Success' ↦*□ ps2 ∗ reqOpsRoC ps2 c.success ∗
        req.Failure' ↦*□ ps3 ∗ reqOpsRoC ps3 c.failure ∗
        ⌜req.unknownFields' = slice.nil ∧ txnReqToM c = t ∧ txnReqUfNil c ∧
          txnReqSize c ≤ txnWireLen t⌝ := by
  simp only [pbTxnRequest]
  unfold txnReqFrozenAt
  iintro ⟨%req, Hl, ⟨%c, %ps1, %ps2, %ps3, #H1, #Hc, #H2, #Hs, #H3, #Hf, %Hv⟩, %h⟩
  obtain ⟨rfl, hn, hok⟩ := Hv
  iexists req, c, ps1, ps2, ps3
  iframe Hl H1 Hc H2 Hs H3 Hf
  ipureintro
  exact ⟨h.1, rfl, hn, txnReqSize_le_wire c hn hok hw⟩

theorem pbTxnRequestU_send_own (inp : Loc) (t : TxnModel) :
    (pbTxnRequestU (GF := GF)).send inp t ⊢ ∃ v : etcdserverpb.TxnRequest, inp ↦ v := by
  rw [pbTxnRequestU_send]
  unfold txnReqSendU
  simp only [pbTxnReqO_ownC_eq]
  unfold txnReqOwnC txnReqOwnP
  iintro ⟨%c, ⟨%sc, %s1, %s2, %s3, %ps1, %ps2, %ps3, %v, Hl, -⟩, -⟩
  iexists v; iexact Hl

/-! ## The reply -/

theorem pbTxnResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.TxnResponse) ⊢ (pbTxnResponseU (GF := GF)).blank l := .rfl

theorem pbTxnResponseU_recv_view (l : Loc) (m : TxnRespM) :
    (pbTxnResponseU (GF := GF)).recv l m ∗ (pbTxnResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> txnRespMsg l m := by
  simp only [pbTxnResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (txnRespMsgU_msg l m)
  iexact H

end defs

end EtcdGrove
end Perennial
