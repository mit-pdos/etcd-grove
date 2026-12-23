/- The proxy's two branches as requests sent by the client. The wire model
forgets the client's internal sortSet flag, even for an unsorted range. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnFrozen
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeModel

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.grpcproxy
open EtcdPb

/-- The tree returned by TxnRequestToOp on the decoder's frozen view. -/
def proxyTxn (t : TxnReqC) : OpT :=
  .txn OpFull.txnInit (txnWire t).cmps (proxyOps (txnWire t).thenOps) (proxyOps (txnWire t).elseOps)

mutual
/-- A field condition on every range in either branch at any depth. -/
def txnRanges (P : RangeReqC → Prop) : TxnReqC → Prop
  | .mk _ ss fs _ => reqOpsRanges P ss ∧ reqOpsRanges P fs

def reqOpRanges (P : RangeReqC → Prop) : ReqOpC → Prop
  | ⟨some (.range r), _⟩ => P r
  | ⟨some (.txn t), _⟩ => txnRanges P t
  | _ => True

def reqOpsRanges (P : RangeReqC → Prop) : List ReqOpC → Prop
  | [] => True
  | c :: cs => reqOpRanges P c ∧ reqOpsRanges P cs
end

/-- WithSort reduces an explicit ascending key sort to the default order. -/
def canonicalSort (r : RangeReqC) : Prop :=
  ¬ (r.sortTarget = W32 0 ∧ r.sortOrder = W32 1)

mutual
/-- The comparisons and both branches are unchanged on the wire for canonical
sorts. This identity needs no assumptions about revisions or ignored put fields. -/
theorem proxyTxn_wire : ∀ t : TxnReqC, txnRanges canonicalSort t →
    (proxyTxn t).wire = .txn (txnReqToM t).cmps (txnReqToM t).thenOps (txnReqToM t).elseOps
  | .mk cs ss fs _, h => by
    simp only [txnRanges] at h
    simp only [proxyTxn, txnWire, txnReqToM, OpT.wire, proxyOps_wire ss h.1, proxyOps_wire fs h.2]

theorem proxyOp_wire : ∀ c : ReqOpC, reqOpRanges canonicalSort c →
    (proxyOp (reqOpWire c)).wire = reqOpToM c
  | ⟨none, _⟩, _ => rfl
  | ⟨some (.range r), _⟩, h => by
    have hr : rangeWireOf (proxyRange (rangeReqToM r)) = rangeReqToM r :=
      rangeWireOf_proxyRange r.key r.rangeEnd r.revision r.limit r.sortOrder r.sortTarget
        r.serializable r.keysOnly r.countOnly r.minModRevision r.maxModRevision
        r.minCreateRevision r.maxCreateRevision h
    exact congrArg TxnOp.get hr
  | ⟨some (.put _), _⟩, _ => rfl
  | ⟨some (.delRange _), _⟩, _ => rfl
  | ⟨some (.txn t), _⟩, h => proxyTxn_wire t h

theorem proxyOps_wire : ∀ cs : List ReqOpC, reqOpsRanges canonicalSort cs →
    OpT.wireL (proxyOps (reqOpsWire cs)) = reqOpsToM cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [reqOpsRanges] at h
    simp only [reqOpsWire, proxyOps, OpT.wireL, reqOpsToM, proxyOp_wire c h.1, proxyOps_wire cs h.2]
end

theorem putReq_txnOpOf (r : PutReqC) (hv : r.ignoreValue = true → r.value = [])
    (hl : txn.putWireOk (putReqToM r)) :
    txnOpOf (putReqToM r) = some (txn.putTxnOp (putReqToM r)) := by
  change r.ignoreLease = true → r.lease = W64 0 at hl
  cases h1 : r.ignoreValue <;> cases h2 : r.ignoreLease <;>
    simp [h1, h2] at hv hl <;>
    simp [txnOpOf, txn.putTxnOp, putReqToM, txn.putOpOf, h1, h2, hv, hl]

mutual
/-- The client's partial transaction model admits current ranges and puts
without a value or lease that the request says to ignore. -/
theorem proxyTxn_txnOps : ∀ t : TxnReqC, txnReqOkM t → (txnWire t).wireOk →
    txnRanges (fun r => r.revision = W64 0) t →
    ∃ ts es, OpT.txnOps (proxyOps (txnWire t).thenOps) = some ts ∧
      OpT.txnOps (proxyOps (txnWire t).elseOps) = some es
  | .mk cs ss fs _, h, hw, hr => by
    simp only [txnReqOkM] at h
    simp only [txnWire, txn.TxnModelW.wireOk] at hw
    simp only [txnRanges] at hr
    obtain ⟨ts, ht⟩ := proxyOps_txnOps ss h.2.1 hw.1 hr.1
    obtain ⟨es, he⟩ := proxyOps_txnOps fs h.2.2 hw.2 hr.2
    exact ⟨ts, es, ht, he⟩

theorem proxyOp_txnOp : ∀ c : ReqOpC, reqOpOkM c → (reqOpWire c).wireOk →
    reqOpRanges (fun r => r.revision = W64 0) c →
    ∃ op, (proxyOp (reqOpWire c)).txnOp = some op
  | ⟨none, _⟩, h, _, _ => by simp only [reqOpOkM] at h
  | ⟨some (.range r), _⟩, _, _, hr => by
    refine ⟨.get (proxyRange (rangeReqToM r)), ?_⟩
    change r.revision = W64 0 at hr
    change (if r.revision = W64 0 then some (TxnOp.get (proxyRange (rangeReqToM r))) else none) = _
    rw [ite_eq_left hr]
  | ⟨some (.put r), _⟩, h, hw, _ => ⟨_, putReq_txnOpOf r h hw⟩
  | ⟨some (.delRange r), _⟩, _, _, _ => ⟨.delete (delRangeReqToM r), rfl⟩
  | ⟨some (.txn t), _⟩, h, hw, hr => by
    obtain ⟨ts, es, ht, he⟩ := proxyTxn_txnOps t h hw hr
    refine ⟨.txn (txnWire t).cmps ts es, ?_⟩
    simp only [reqOpWire, proxyOp, OpT.txnOp, ht, he]

theorem proxyOps_txnOps : ∀ cs : List ReqOpC, reqOpsOkM cs → txn.TxnOpW.opsWireOk (reqOpsWire cs) →
    reqOpsRanges (fun r => r.revision = W64 0) cs →
    ∃ ops, OpT.txnOps (proxyOps (reqOpsWire cs)) = some ops
  | [], _, _, _ => ⟨[], rfl⟩
  | c :: cs, h, hw, hr => by
    simp only [reqOpsOkM] at h
    simp only [reqOpsWire, txn.TxnOpW.opsWireOk] at hw
    simp only [reqOpsRanges] at hr
    obtain ⟨op, ho⟩ := proxyOp_txnOp c h.1 hw.1 hr.1
    obtain ⟨ops, hs⟩ := proxyOps_txnOps cs h.2 hw.2 hr.2
    exact ⟨op :: ops, by simp only [reqOpsWire, proxyOps, OpT.txnOps, ho, hs]⟩
end

/-- The client tree has a transaction model for each branch, and sending this
transaction recovers the original model including all nested comparisons. -/
theorem proxyTxn_forward [GooseExts] (t : TxnReqC) (h : txnReqOkM t) (hw : (txnWire t).wireOk)
    (hr : txnRanges (fun r => r.revision = W64 0) t) (hs : txnRanges canonicalSort t) :
    ∃ ts es, OpT.txnOps (proxyOps (txnWire t).thenOps) = some ts ∧
      OpT.txnOps (proxyOps (txnWire t).elseOps) = some es ∧
      (proxyTxn t).txnOp = some (.txn (txnWire t).cmps ts es) ∧
      txnWireOf ⟨(txnWire t).cmps, ts, es⟩ = txnReqToM t := by
  obtain ⟨ts, es, ht, he⟩ := proxyTxn_txnOps t h hw hr
  have hm : (proxyTxn t).txnOp = some (.txn (txnWire t).cmps ts es) := by
    simp only [proxyTxn, OpT.txnOp, ht, he]
  refine ⟨ts, es, ht, he, hm, ?_⟩
  have hw' := (OpT.wire_txnOp _ _ hm).symm.trans (proxyTxn_wire t hs)
  rw [opWire_txn, TxnOp.txn.injEq] at hw'
  simp only [txnWireOf, hw'.1, hw'.2.1, hw'.2.2]

end Perennial.EtcdGrove.grpcproxy
end
