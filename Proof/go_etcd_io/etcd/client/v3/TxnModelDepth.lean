/-
**A transaction model's nesting, as protobuf counts it** (#81, option (1), 2026-12-05): `txnModelDepth t` is
the nesting of a `*pb.TxnRequest` holding `t` (`EtcdPb.txnReqDepth` read on the model: the request itself, a
level for its comparisons, two for a get, put or delete (`RequestOp` and its member), and a nested
transaction's `RequestOp` above its own). protobuf-go's `Unmarshal` refuses a message nested deeper than
`EtcdPb.pbRecursionLimit`; its `Marshal` does not check it, so a sender proves it of what it sends (the
generated client's `kVClient.Txn.spec` takes `txnModelDepth t ≤ pbRecursionLimit`). Heap-free; the specs'
vocabulary (a defs module the client's specs import).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestWire

@[expose] public section

namespace Perennial
namespace EtcdGrove

mutual
/-- **An operation's nesting** in a `*pb.TxnRequest` (its `RequestOp` included): a get, put or delete `2`,
a nested transaction one above its `TxnRequest`'s. -/
def txnOpDepth : TxnOp → Nat
  | .txn cs ts es => 2 + max (if cs.isEmpty then 0 else 1) (max (txnOpsDepth ts) (txnOpsDepth es))
  | _ => 2
/-- The operations' deepest nesting (`0` for none). -/
def txnOpsDepth : List TxnOp → Nat
  | [] => 0
  | o :: os => max (txnOpDepth o) (txnOpsDepth os)
end

/-- **A transaction's nesting as a `*pb.TxnRequest`** (`EtcdPb.txnReqDepth` on the model: the request, a
level for its comparisons if any, its operations'). -/
def txnModelDepth (t : TxnModel) : Nat :=
  1 + max (if t.cmps.isEmpty then 0 else 1) (max (txnOpsDepth t.thenOps) (txnOpsDepth t.elseOps))

theorem txnOpDepth_txn (cs : List CmpModel) (ts es : List TxnOp) :
    txnOpDepth (.txn cs ts es) = 1 + txnModelDepth ⟨cs, ts, es⟩ := by
  simp only [txnOpDepth, txnModelDepth]; omega

theorem txnOpDepth_ge_two (op : TxnOp) : 2 ≤ txnOpDepth op := by
  cases op <;> simp only [txnOpDepth] <;> omega

/-- A put's operation (`txn.putTxnOp`) is a leaf. -/
theorem txnOpDepth_putTxnOp (o : OpFull) : txnOpDepth (txn.putTxnOp o) = 2 := by
  unfold txn.putTxnOp
  split
  · rfl
  · split <;> rfl

theorem txnOpsDepth_le {os : List TxnOp} {n : Nat} (h : ∀ o ∈ os, txnOpDepth o ≤ n) : txnOpsDepth os ≤ n := by
  induction os with
  | nil => simp only [txnOpsDepth]; omega
  | cons o os ih =>
    simp only [txnOpsDepth]
    have h1 := h o (List.mem_cons_self ..)
    have h2 := ih (fun o' ho => h o' (List.mem_cons_of_mem _ ho))
    omega

theorem txnOpsDepth_mem_le {os : List TxnOp} {o : TxnOp} (h : o ∈ os) : txnOpDepth o ≤ txnOpsDepth os := by
  induction os with
  | nil => simp at h
  | cons d os ih =>
    simp only [txnOpsDepth]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

end EtcdGrove
end Perennial
