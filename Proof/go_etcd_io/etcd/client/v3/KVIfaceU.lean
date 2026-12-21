/-
**`KVIface.lean`'s laws, proved for the KV models restated over protobuf's instances** (#81 step S-B, helper
s8k, 2026-12-05): the same statements over `pbPutRequestU`, `pbRangeRequestU`, `pbDeleteRangeRequestU`,
`pbCompactionRequestU` (`KVRequestCodec.lean`), `pbPutResponseU`, `pbDeleteRangeResponseU`,
`pbCompactionResponseU` (`KVRespCodec.lean`) and `pbRangeResponseU` (`RangeRespCodec.lean`). At the switch
these proofs replace `KVIface.lean`'s (the `U` suffixes dropped). No proof here unfolds an old model's text:

- a producer builds the instance's owned message from the literal (the intro law, `↦*□` bytes fields an instance
  of its any fraction, the unknown fields `nil`);
- the request comes back as the instance's owned message, whose `anyC` is a points-to;
- a reader applies the codec file's compatible direction (`*MsgU_msg`, `rangeRespRecvU_recv`).

(#100, 2026-12-19) The registered reply models now hand the decoded key-values' `Key` fields out owned
(`KVIface.lean`'s reader laws give `client.putRespMsgK`, `rangeRespMsgO` with `client.kvsIsK`, ...); the reader laws
here still give the read-only views (`putRespMsg`, `rangeRespMsg`, `delRespMsg`): the switch needs the instances'
`decC` to hand the key-values out owned first.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec
public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec
public import Proof.go_etcd_io.etcd.client.v3.RangeRespCodec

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

/-! ## `Put` -/

theorem pbPutRequestU_send_intro (inp : Loc) (req : etcdserverpb.PutRequest) (k v : GoString)
    (hu : req.unknownFields' = slice.nil)
    (hw : (pbPutRequestU (GF := GF)).wireLen (putReqOp req k v) < grpcMsgMax) :
    inp ↦ req ∗ req.Key' ↦*□ k ∗ req.Value' ↦*□ v ⊢
      |={⊤}=> (pbPutRequestU (GF := GF)).send inp (putReqOp req k v) := by
  rw [pbPutRequestU_send]
  unfold putReqSendU
  simp only [pbPutReqO_ownC_eq]
  iintro ⟨Hl, Hk, Hv⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨k, v, req.Lease', req.PrevKv', req.IgnoreValue', req.IgnoreLease', []⟩ : PutReqC)
  isplitl [Hl Hk Hv Hu]
  · iapply (putReqOwnC_intro inp req DFrac.discard DFrac.discard (DFrac.own 1) k v [] (ufWire_nil _))
    iframe Hl Hk
    iframe
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl, hw⟩

theorem pbPutRequestU_send_own (inp : Loc) (o : OpFull) :
    (pbPutRequestU (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.PutRequest, inp ↦ v := by
  rw [pbPutRequestU_send]
  unfold putReqSendU
  simp only [pbPutReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := putReqOwnC_any inp c $$ Hc
  iunfold putReqAny at H
  iexact H

theorem pbPutResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.PutResponse) ⊢ (pbPutResponseU (GF := GF)).blank l := .rfl

theorem pbPutResponseU_recv_view (l : Loc) (m : PutRespM) :
    (pbPutResponseU (GF := GF)).recv l m ∗ (pbPutResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> putRespMsg l m := by
  simp only [pbPutResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (putRespMsgU_msg l m)
  iexact H

/-! ## `Range` -/

theorem pbRangeRequestU_send_intro (inp : Loc) (req : etcdserverpb.RangeRequest) (k e : GoString)
    (hu : req.unknownFields' = slice.nil)
    (hw : (pbRangeRequestU (GF := GF)).wireLen (rangeReqOp req k e) < grpcMsgMax) :
    inp ↦ req ∗ req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ⊢
      |={⊤}=> (pbRangeRequestU (GF := GF)).send inp (rangeReqOp req k e) := by
  rw [pbRangeRequestU_send]
  unfold rangeReqSendU
  simp only [pbRangeReqO_ownC_eq]
  iintro ⟨Hl, Hk, He⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨k, e, req.Limit', req.Revision', req.SortOrder', req.SortTarget', req.Serializable',
    req.KeysOnly', req.CountOnly', req.MinModRevision', req.MaxModRevision', req.MinCreateRevision',
    req.MaxCreateRevision', []⟩ : RangeReqC)
  isplitl [Hl Hk He Hu]
  · iapply (rangeReqOwnC_intro inp req DFrac.discard DFrac.discard (DFrac.own 1) k e [] (ufWire_nil _))
    iframe Hl Hk
    iframe
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl, hw⟩

theorem pbRangeRequestU_send_own (inp : Loc) (o : OpFull) :
    (pbRangeRequestU (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.RangeRequest, inp ↦ v := by
  rw [pbRangeRequestU_send]
  unfold rangeReqSendU
  simp only [pbRangeReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := rangeReqOwnC_any inp c $$ Hc
  iunfold rangeReqAny at H
  iexact H

theorem pbRangeResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.RangeResponse) ⊢ (pbRangeResponseU (GF := GF)).blank l := .rfl

theorem pbRangeResponseU_recv_view (l : Loc) (m : RangeRespM) :
    (pbRangeResponseU (GF := GF)).recv l m ∗ (pbRangeResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> rangeRespMsg l m := by
  simp only [pbRangeResponseU]
  iintro H
  ihave H2 := rangeRespRecvU_recv l m $$ H
  iunfold rangeRespRecv at H2
  icases H2 with ⟨⟨%Hnn, %h, #HH, #Hh, #HM, #HC⟩, %sl, %ps, #HK, Hsl, #Hkvs⟩
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  imodintro
  unfold rangeRespMsg
  isplitr
  · ipureintro; exact Hnn
  iexists h, sl, ps
  iframe #

/-! ## `DeleteRange` -/

theorem pbDeleteRangeRequestU_send_intro (inp : Loc) (req : etcdserverpb.DeleteRangeRequest) (k e : GoString)
    (hu : req.unknownFields' = slice.nil)
    (hw : (pbDeleteRangeRequestU (GF := GF)).wireLen (deleteReqOp req k e) < grpcMsgMax) :
    inp ↦ req ∗ req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ⊢
      |={⊤}=> (pbDeleteRangeRequestU (GF := GF)).send inp (deleteReqOp req k e) := by
  rw [pbDeleteRangeRequestU_send]
  unfold delRangeReqSendU
  simp only [pbDelRangeReqO_ownC_eq]
  iintro ⟨Hl, Hk, He⟩
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨k, e, req.PrevKv', []⟩ : DelRangeReqC)
  isplitl [Hl Hk He Hu]
  · iapply (delRangeReqOwnC_intro inp req DFrac.discard DFrac.discard (DFrac.own 1) k e [] (ufWire_nil _))
    iframe Hl Hk
    iframe
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl, hw⟩

theorem pbDeleteRangeRequestU_send_own (inp : Loc) (o : OpFull) :
    (pbDeleteRangeRequestU (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.DeleteRangeRequest, inp ↦ v := by
  rw [pbDeleteRangeRequestU_send]
  unfold delRangeReqSendU
  simp only [pbDelRangeReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := delRangeReqOwnC_any inp c $$ Hc
  iunfold delRangeReqAny at H
  iexact H

theorem pbDeleteRangeResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.DeleteRangeResponse) ⊢ (pbDeleteRangeResponseU (GF := GF)).blank l := .rfl

theorem pbDeleteRangeResponseU_recv_view (l : Loc) (m : DelRespM) :
    (pbDeleteRangeResponseU (GF := GF)).recv l m ∗ (pbDeleteRangeResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> delRespMsg l m := by
  simp only [pbDeleteRangeResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (delRespMsgU_msg l m)
  iexact H

/-! ## `Compact` -/

theorem pbCompactionRequestU_send_intro (inp : Loc) (req : etcdserverpb.CompactionRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbCompactionRequestU (GF := GF)).send inp ⟨req.Revision', req.Physical'⟩ := by
  rw [pbCompactionRequestU_send]
  unfold compactReqSendU
  simp only [pbCompactReqO_ownC_eq]
  iintro Hl
  ihave Hu := ownSlice_nil (V := w8) (GF := GF) (DFrac.own 1)
  rw [← hu]
  imodintro
  iexists (⟨req.Revision', req.Physical', []⟩ : CompactReqC)
  isplitl [Hl Hu]
  · iapply (compactReqOwnC_intro inp req (DFrac.own 1) [] (ufWire_nil _))
    iframe Hl
    iexact Hu
  · ipureintro; exact ⟨rfl, rfl⟩

theorem pbCompactionRequestU_send_own (inp : Loc) (o : CompactReqM) :
    (pbCompactionRequestU (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.CompactionRequest, inp ↦ v := by
  rw [pbCompactionRequestU_send]
  unfold compactReqSendU
  simp only [pbCompactReqO_ownC_eq]
  iintro ⟨%c, Hc, -⟩
  ihave H := compactReqOwnC_any inp c $$ Hc
  iunfold compactReqAny at H
  iexact H

theorem pbCompactionRequestU_wireLen (o : CompactReqM) : (pbCompactionRequestU (GF := GF)).wireLen o = 13 :=
  rfl

theorem pbCompactionResponseU_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.CompactionResponse) ⊢ (pbCompactionResponseU (GF := GF)).blank l := .rfl

theorem pbCompactionResponseU_recv_view (l : Loc) (m : CompactRespM) :
    (pbCompactionResponseU (GF := GF)).recv l m ∗ (pbCompactionResponseU (GF := GF)).recvOwn l m ⊢
      |={⊤}=> compactRespMsg l m := by
  simp only [pbCompactionResponseU]
  iintro ⟨H, -⟩
  imodintro
  iapply (compactRespMsgU_msg l m)
  iexact H

end defs

end EtcdGrove
end Perennial
