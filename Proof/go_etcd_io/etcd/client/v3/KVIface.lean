/-
**The interface of the KV service's grpc message models on the client side** (#81 step S-B, helper s8k,
2026-12-05; the pattern of QuePaxa's `ConsensusIface.lean`): what the generated stubs
(`etcdserverpb/kVClient__{Put,Range,DeleteRange,Compact}.lean`) use of `pbPutRequest`, `pbRangeRequest`,
`pbDeleteRangeRequest`, `pbCompactionRequest` and of their replies' models (`InvKVConn.lean`), so that no
client proof unfolds a model's `send`/`recv`/`recvOwn`/`blank`.

- **Producer laws** (`*_send_intro`): the request literal the stub is handed (`inp ↦ req`, its bytes fields
  read-only, no unknown fields, its `wireLen` below grpc's), is the model's `send`.
- **Return laws** (`*_send_own`): what `Invoke` gives back of the request is an owned struct.
- **Blank laws** (`*_blank_intro`): the stub's zero reply is the model's `blank`.
- **Reader laws** (`*_recv_view`): the model's `recv` and `recvOwn` give the client's view of the reply
  (`client.putRespMsgK`, `rangeRespMsgO`, `client.delRespMsgK`, `compactRespMsg`: the decoded key-values' `Key`
  fields owned since #100).
- `pbCompactionRequest_wireLen`: the compaction request's bound.

Every statement names only the models' fields, points-to of literals, pure values and the views, and is
proved again for the models restated over protobuf's instances (`KVIfaceU.lean`, the `pb*U` of
`KVRequestCodec.lean`, `KVRespCodec.lean`, `RangeRespCodec.lean`). At the switch the models' texts are replaced
by those and these proofs by `KVIfaceU.lean`'s; the client proofs do not change.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KVRespCodec

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## `Put` -/

theorem pbPutRequest_send_intro (inp : Loc) (req : etcdserverpb.PutRequest) (k v : GoString)
    (hu : req.unknownFields' = slice.nil)
    (_hw : (pbPutRequest (GF := GF)).wireLen (putReqOp req k v) < grpcMsgMax) :
    inp ↦ req ∗ req.Key' ↦*□ k ∗ req.Value' ↦*□ v ⊢
      |={⊤}=> (pbPutRequest (GF := GF)).send inp (putReqOp req k v) := by
  simp only [pbPutRequest]
  iintro ⟨Hl, #Hk, #Hv⟩
  imodintro
  iexists req, k, v
  iframe Hl Hk Hv
  ipureintro; exact ⟨rfl, hu⟩

theorem pbPutRequest_send_own (inp : Loc) (o : OpFull) :
    (pbPutRequest (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.PutRequest, inp ↦ v := by
  simp only [pbPutRequest]
  iintro ⟨%req, %k, %v, Hl, -⟩
  iexists req; iexact Hl

theorem pbPutResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.PutResponse) ⊢ (pbPutResponse (GF := GF)).blank l := .rfl

theorem pbPutResponse_recv_view (l : Loc) (m : PutRespM) :
    (pbPutResponse (GF := GF)).recv l m ∗ (pbPutResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> client.putRespMsgK l m := by
  simp only [pbPutResponse]
  iintro ⟨-, H⟩; imodintro; iapply (and_elim_l (PROP := IProp GF)) $$ H

/-! ## `Range` -/

theorem pbRangeRequest_send_intro (inp : Loc) (req : etcdserverpb.RangeRequest) (k e : GoString)
    (hu : req.unknownFields' = slice.nil)
    (_hw : (pbRangeRequest (GF := GF)).wireLen (rangeReqOp req k e) < grpcMsgMax) :
    inp ↦ req ∗ req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ⊢
      |={⊤}=> (pbRangeRequest (GF := GF)).send inp (rangeReqOp req k e) := by
  simp only [pbRangeRequest]
  iintro ⟨Hl, #Hk, #He⟩
  imodintro
  iexists req, k, e
  iframe Hl Hk He
  ipureintro; exact ⟨rfl, hu⟩

theorem pbRangeRequest_send_own (inp : Loc) (o : OpFull) :
    (pbRangeRequest (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.RangeRequest, inp ↦ v := by
  simp only [pbRangeRequest]
  iintro ⟨%req, %k, %e, Hl, -⟩
  iexists req; iexact Hl

theorem pbRangeResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.RangeResponse) ⊢ (pbRangeResponse (GF := GF)).blank l := .rfl

theorem pbRangeResponse_recv_view (l : Loc) (m : RangeRespM) :
    (pbRangeResponse (GF := GF)).recv l m ∗ (pbRangeResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> rangeRespMsgO l m := by
  simp only [pbRangeResponse]
  unfold rangeRespMsgO
  iintro ⟨Hr, H⟩; imodintro; iframe Hr
  iapply (and_elim_l (PROP := IProp GF)) $$ H

/-! ## `DeleteRange` -/

theorem pbDeleteRangeRequest_send_intro (inp : Loc) (req : etcdserverpb.DeleteRangeRequest) (k e : GoString)
    (hu : req.unknownFields' = slice.nil)
    (_hw : (pbDeleteRangeRequest (GF := GF)).wireLen (deleteReqOp req k e) < grpcMsgMax) :
    inp ↦ req ∗ req.Key' ↦*□ k ∗ req.RangeEnd' ↦*□ e ⊢
      |={⊤}=> (pbDeleteRangeRequest (GF := GF)).send inp (deleteReqOp req k e) := by
  simp only [pbDeleteRangeRequest]
  iintro ⟨Hl, #Hk, #He⟩
  imodintro
  iexists req, k, e
  iframe Hl Hk He
  ipureintro; exact ⟨rfl, hu⟩

theorem pbDeleteRangeRequest_send_own (inp : Loc) (o : OpFull) :
    (pbDeleteRangeRequest (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.DeleteRangeRequest, inp ↦ v := by
  simp only [pbDeleteRangeRequest]
  iintro ⟨%req, %k, %e, Hl, -⟩
  iexists req; iexact Hl

theorem pbDeleteRangeResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.DeleteRangeResponse) ⊢ (pbDeleteRangeResponse (GF := GF)).blank l := .rfl

theorem pbDeleteRangeResponse_recv_view (l : Loc) (m : DelRespM) :
    (pbDeleteRangeResponse (GF := GF)).recv l m ∗ (pbDeleteRangeResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> client.delRespMsgK l m := by
  simp only [pbDeleteRangeResponse]
  iintro ⟨-, H⟩; imodintro; iapply (and_elim_l (PROP := IProp GF)) $$ H

/-! ## `Compact` -/

theorem pbCompactionRequest_send_intro (inp : Loc) (req : etcdserverpb.CompactionRequest)
    (hu : req.unknownFields' = slice.nil) :
    inp ↦ req ⊢ |={⊤}=> (pbCompactionRequest (GF := GF)).send inp ⟨req.Revision', req.Physical'⟩ := by
  simp only [pbCompactionRequest]
  iintro Hl
  imodintro
  iexists req
  iframe Hl
  ipureintro; exact ⟨rfl, hu⟩

theorem pbCompactionRequest_send_own (inp : Loc) (o : CompactReqM) :
    (pbCompactionRequest (GF := GF)).send inp o ⊢ ∃ v : etcdserverpb.CompactionRequest, inp ↦ v := by
  simp only [pbCompactionRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-- **A compaction request's bound** (13 bytes). -/
theorem pbCompactionRequest_wireLen (o : CompactReqM) : (pbCompactionRequest (GF := GF)).wireLen o = 13 := rfl

theorem pbCompactionResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.CompactionResponse) ⊢ (pbCompactionResponse (GF := GF)).blank l := .rfl

theorem pbCompactionResponse_recv_view (l : Loc) (m : CompactRespM) :
    (pbCompactionResponse (GF := GF)).recv l m ∗ (pbCompactionResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> compactRespMsg l m := by
  simp only [pbCompactionResponse]
  iintro ⟨H, -⟩; imodintro
  iapply compactRespMsgU_msg
  iExactEq H; rfl

end defs

end EtcdGrove
end Perennial
