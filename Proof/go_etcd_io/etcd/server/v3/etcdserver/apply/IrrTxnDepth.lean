/-
**A decoded `InternalRaftRequest`'s transaction is within protobuf-go's recursion limit** (#81, option (1),
2026-12-05): `irrDecode`'s decoder (`irrDecodeD pbRecursionLimit`) refuses a `txn` nested deeper than the limit
(one level below the request: `irrWTxn.marshals`), and a transaction's model is at most one level deeper than its
content (a `RequestOp` without a member, read as an empty nested transaction). Heap-free.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.IrrModel
public import Proof.go_etcd_io.etcd.client.v3.TxnModelDepth

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace apply

open EtcdPb

mutual
theorem reqOpOfC_depth : ∀ c : ReqOpC, txnOpDepth (txn.TxnOpW.toOp (reqOpOfC c)) ≤ reqOpDepth c + 1
  | ⟨some (.range _), _⟩ => by simp [reqOpOfC, txn.TxnOpW.toOp, reqOpDepth, txnOpDepth]
  | ⟨some (.put _), _⟩ => by
    simp only [reqOpOfC, txn.TxnOpW.toOp, txnOpDepth_putTxnOp, reqOpDepth]; omega
  | ⟨some (.delRange _), _⟩ => by simp [reqOpOfC, txn.TxnOpW.toOp, reqOpDepth, txnOpDepth]
  | ⟨some (.txn t), _⟩ => by
    have h := txnOfC_depth t
    simp only [reqOpOfC, txn.TxnOpW.toOp, txnOpDepth_txn, reqOpDepth]
    change 1 + txnModelDepth (txnOfC t).toModel ≤ 1 + txnReqDepth t + 1
    omega
  | ⟨none, _⟩ => by simp [reqOpOfC, txn.TxnOpW.toOp, txn.TxnOpW.toOps, reqOpDepth, txnOpDepth, txnOpsDepth]
/-- **A `TxnRequest`'s model is at most one level deeper than its content.** -/
theorem txnOfC_depth : ∀ t : TxnReqC, txnModelDepth (txnOfC t).toModel ≤ txnReqDepth t + 1
  | .mk cs ss fs _ => by
    have h1 := reqOpsOfC_depth ss
    have h2 := reqOpsOfC_depth fs
    simp only [txnOfC, txn.TxnModelW.toModel, txnModelDepth, txnReqDepth]
    rcases cs with _ | ⟨c, cs⟩ <;> simp only [List.map_nil, List.map_cons, List.isEmpty_nil,
      List.isEmpty_cons, reduceCtorEq, ↓reduceIte] <;> omega
theorem reqOpsOfC_depth : ∀ cs : List ReqOpC,
    txnOpsDepth (txn.TxnOpW.toOps (reqOpsOfC cs)) ≤ reqOpsDepth cs + 1
  | [] => by simp [reqOpsOfC, txn.TxnOpW.toOps, txnOpsDepth, reqOpsDepth]
  | c :: cs => by
    have h1 := reqOpOfC_depth c
    have h2 := reqOpsOfC_depth cs
    simp only [reqOpsOfC, txn.TxnOpW.toOps, txnOpsDepth, reqOpsDepth]; omega
end

/-- **A decoded request's transaction is within protobuf-go's recursion limit**: `irrDecode` refuses a
deeper one. -/
theorem irrDecode_txnDepth {bs : List w8} {rq : IRRModel} (h : irrDecode bs = some rq) :
    ∀ t, rq.txn = some t → txnModelDepth t ≤ pbRecursionLimit := by
  obtain ⟨c, hc, -, rfl⟩ := irrDecode_eq_some h
  intro t ht
  have hm := (irrDecodeC_valid hc).2.2.2.2.1
  simp only [IRRModel.txn, irrOfC] at ht
  cases hct : c.txn with
  | none => rw [hct] at ht; cases ht
  | some x =>
    rw [hct] at ht
    injection ht with ht
    subst ht
    have h1 : txnReqDepth x + 1 ≤ pbRecursionLimit := hm x hct
    have h2 := txnOfC_depth x
    omega

end apply
end EtcdGrove
end Perennial
