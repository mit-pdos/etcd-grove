/-
**The interface of the KV service's `Txn` grpc message models on the client side** (#81 step S-B for Txn,
worker-b57933be, 2026-12-05; grpc lead 7444229990; `KVIface.lean`'s pattern): what the generated stub
`etcdserverpb/kVClient__Txn.lean` uses of `pbTxnRequest` and `pbTxnResponse` (`InvKVConn.lean`), so that no
client proof unfolds the models' `send`/`recv`/`recvOwn`/`blank`. Proved again over the models restated on
protobuf's instances in `TxnIfaceU.lean` (`pbTxnRequestU`, `TxnReqCodec.lean`; `pbTxnResponseU`,
`TxnRespCodec.lean`); at the switch S6 these proofs give way to those.

- **The producer law** (`pbTxnRequest_send_intro`) is over `txnReqFrozenAt`, not `txnReqAt`. The restated send
  owns the request with its comparisons and operations frozen as protobuf's messages and no unknown fields at
  any level; the old `txnReqAt` (read-only cells, nested unknown fields free and possibly shared: the F10 sweep,
  `notes/axiom-review/f10-sweep.md`) gives neither. `txnReqFrozenAt` is the literal form the restated send needs
  (`txnReqOwnC_intro`'s), and it gives the old one (`txnReqFrozenAt_txnReqAt`, `TxnFrozenView.lean`). The
  client's `txn.Commit` produces `txnReqFrozenAt` (ledger "Txn requests frozen at birth"), which is also the
  registered model's `send` since 2026-12-05 (ledger "S6T: the Txn request model's `send` frozen").
- **Return law** (`pbTxnRequest_send_own`): what `Invoke` gives back of the request is an owned struct.
- **Blank law** (`pbTxnResponse_blank_intro`): the stub's zero reply is the model's `blank`.
- **Reader law** (`pbTxnResponse_recv_view`): the model's `recv` and `recvOwn` give the client's view of the
  reply, `txnRespMsg`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.TxnFrozen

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

/-! ## The request -/

theorem pbTxnRequest_send_intro (inp : Loc) (req : etcdserverpb.TxnRequest) (t : TxnModel)
    (hu : req.unknownFields' = slice.nil)
    (_hw : (pbTxnRequest (GF := GF)).wireLen t < grpcMsgMax)
    (hd : txnModelDepth t ≤ pbRecursionLimit) :
    inp ↦ req ∗ txnReqFrozenAt req t ⊢ |={⊤}=> (pbTxnRequest (GF := GF)).send inp t := by
  simp only [pbTxnRequest]
  iintro ⟨Hl, #Hf⟩
  imodintro
  iexists req
  iframe Hl Hf
  ipureintro; exact ⟨hu, hd⟩

theorem pbTxnRequest_send_own (inp : Loc) (t : TxnModel) :
    (pbTxnRequest (GF := GF)).send inp t ⊢ ∃ v : etcdserverpb.TxnRequest, inp ↦ v := by
  simp only [pbTxnRequest]
  iintro ⟨%req, Hl, -⟩
  iexists req; iexact Hl

/-! ## The reply -/

theorem pbTxnResponse_blank_intro (l : Loc) :
    l ↦ (zero_val etcdserverpb.TxnResponse) ⊢ (pbTxnResponse (GF := GF)).blank l := .rfl

theorem pbTxnResponse_recv_view (l : Loc) (m : TxnRespM) :
    (pbTxnResponse (GF := GF)).recv l m ∗ (pbTxnResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> client.txnRespMsgK l m := by
  simp only [pbTxnResponse]
  iintro ⟨-, H⟩; imodintro; iapply (and_elim_l (PROP := IProp GF)) $$ H

end defs

end EtcdGrove
end Perennial
