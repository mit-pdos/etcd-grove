/- Choose how to use a decoded KV reply at the generated stub. The retry
   and KV layers carry this choice unchanged. -/
module

public import Proof.go_etcd_io.etcd.client.v3.KVIface
public import Proof.go_etcd_io.etcd.client.v3.TxnIface

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode
open go_etcd_io.etcd.cache.v3 (statusErrOk errCellOk)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]

def putViewFor (fwd : Bool) (l : Loc) (m : PutRespM) : IProp GF :=
  if fwd then putRespSend l m else client.putRespMsgK l m

def putCallOutFor (fwd : Bool) (Q : PutRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : PutRespM, putViewFor fwd resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem pbPutResponse_recv_for (fwd : Bool) (l : Loc) (m : PutRespM) :
    (pbPutResponse (GF := GF)).recv l m ∗ (pbPutResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> putViewFor fwd l m := by
  cases fwd
  · exact pbPutResponse_recv_view l m
  simp only [putViewFor, ↓reduceIte, pbPutResponse]
  iintro ⟨-, H⟩
  iapply (and_elim_r (PROP := IProp GF)) $$ H

def rangeViewFor (fwd : Bool) (l : Loc) (m : RangeRespM) : IProp GF :=
  if fwd then rangeRespSend l m else rangeRespMsgO l m

def rangeCallOutFor (fwd : Bool) (Q : RangeRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : RangeRespM, rangeViewFor fwd resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem pbRangeResponse_recv_for (fwd : Bool) (l : Loc) (m : RangeRespM) :
    (pbRangeResponse (GF := GF)).recv l m ∗ (pbRangeResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> rangeViewFor fwd l m := by
  cases fwd
  · exact pbRangeResponse_recv_view l m
  simp only [rangeViewFor, ↓reduceIte, pbRangeResponse]
  iintro ⟨-, H⟩
  iapply (and_elim_r (PROP := IProp GF)) $$ H

def deleteViewFor (fwd : Bool) (l : Loc) (m : DelRespM) : IProp GF :=
  if fwd then delRespSend l m else client.delRespMsgK l m

def deleteCallOutFor (fwd : Bool) (Q : DelRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : DelRespM, deleteViewFor fwd resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem pbDeleteRangeResponse_recv_for (fwd : Bool) (l : Loc) (m : DelRespM) :
    (pbDeleteRangeResponse (GF := GF)).recv l m ∗ (pbDeleteRangeResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> deleteViewFor fwd l m := by
  cases fwd
  · exact pbDeleteRangeResponse_recv_view l m
  simp only [deleteViewFor, ↓reduceIte, pbDeleteRangeResponse]
  iintro ⟨-, H⟩
  iapply (and_elim_r (PROP := IProp GF)) $$ H

def txnViewFor (fwd : Bool) (l : Loc) (m : TxnRespM) : IProp GF :=
  if fwd then txnRespSend l m else client.txnRespMsgK l m

def txnCallOutFor (fwd : Bool) (Q : TxnRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : TxnRespM, txnViewFor fwd resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem pbTxnResponse_recv_for (fwd : Bool) (l : Loc) (m : TxnRespM) :
    (pbTxnResponse (GF := GF)).recv l m ∗ (pbTxnResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> txnViewFor fwd l m := by
  cases fwd
  · exact pbTxnResponse_recv_view l m
  simp only [txnViewFor, ↓reduceIte, pbTxnResponse]
  iintro ⟨-, H⟩
  iapply (and_elim_r (PROP := IProp GF)) $$ H

def compactViewFor (fwd : Bool) (l : Loc) (m : CompactRespM) : IProp GF :=
  if fwd then compactRespSend l m else compactRespMsg l m

def compactCallOutFor (fwd : Bool) (Q : CompactRespM → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ m : CompactRespM, compactViewFor fwd resp m ∗ Q m) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

theorem pbCompactionResponse_recv_for (fwd : Bool) (l : Loc) (m : CompactRespM) :
    (pbCompactionResponse (GF := GF)).recv l m ∗ (pbCompactionResponse (GF := GF)).recvOwn l m ⊢
      |={⊤}=> compactViewFor fwd l m := by
  cases fwd
  · exact pbCompactionResponse_recv_view l m
  simp only [compactViewFor, ↓reduceIte, pbCompactionResponse]
  iintro ⟨H, -⟩; imodintro; iexact H
end Perennial.EtcdGrove
