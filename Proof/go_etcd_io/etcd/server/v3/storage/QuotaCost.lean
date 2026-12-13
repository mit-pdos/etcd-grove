/-
**The quota's cost of a request, over the naturals** (#89 step 2, 2026-12-10; `/shared/tmp/etcd-grove-d4/i89/STEP2.md`).
Lean-first (no Rocq counterpart).

`(*BackendQuota).Cost` (`server/storage/quota.go:136-174`): a put costs `kvOverhead + len(Key) + len(Value)`
(`kvOverhead = 256`), a transaction the larger of its two branches' sums (`costTxn`: `if sizeFailure >
sizeSuccess`), a branch's operation its put's cost, a nested transaction's own cost, a range or a delete
nothing (`costTxnReq`), a lease grant `leaseOverhead = 64`. Go computes it in `int`; `storage.txnCost` and
`storage.QuotaReq.cost` compute it over the naturals, over the wire model of the request (`txn.TxnModelW`:
a put keeps its whole request, its value included even when `IgnoreValue` makes the model's
`putIgnVal` forget it). Every partial sum is at most the total, so the `int` computation is exact when
the total is below `2 ^ 63` (`storage.QuotaReq.fits`): what `storage.BackendQuota.Cost.spec` states.

`apply.txnHasPut`: a put anywhere in a transaction (either branch, any depth); a transaction's cost is
positive iff it has one (`storage.txnCost_pos_iff`): the capped applier's refusal (`capped.go:37-41`,
`Cost(r) > 0`) is a function of the request, given `storage.txnCostFits` (gap G3, `nonissues/
etcd-capped-txn-cost-independent-of-member-quota.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Requests

@[expose] public section

namespace Perennial
namespace EtcdGrove

/-! ## A put anywhere in a transaction -/

namespace apply

mutual
/-- **A put anywhere in the operation** (a nested transaction's both branches, at any depth). -/
def txnOpHasPut : TxnOp → Bool
  | .put .. => true
  | .putKeep .. => true
  | .putIgnVal .. => true
  | .txn _ ts es => txnOpsHasPut ts || txnOpsHasPut es
  | _ => false

/-- A put anywhere in the operations. -/
def txnOpsHasPut : List TxnOp → Bool
  | [] => false
  | o :: os => txnOpHasPut o || txnOpsHasPut os
end

/-- **A put anywhere in the transaction**, either branch, at any depth (what the capped applier
refuses, `capped.go:37-41`; SpecPlan's `IrrOp.cappedRefused` txn arm). -/
def txnHasPut (t : TxnModel) : Bool := txnOpsHasPut t.thenOps || txnOpsHasPut t.elseOps

end apply

/-! ## The cost -/

namespace storage

/-- **`costPut(r)`** (`quota.go:149`) over the naturals: `kvOverhead` (256) and the key's and the value's
lengths. -/
def putCost (o : OpFull) : Nat := 256 + o.key.length + o.val.length

mutual
/-- **`costTxnReq(u)`** (`quota.go:151-159`) over the naturals: a put's `putCost`, a nested
transaction's `costTxn`, a range's or a delete's nothing. -/
def opCost : txn.TxnOpW → Nat
  | .put o => putCost o
  | .txn _ ts es => max (opsCost ts) (opsCost es)
  | _ => 0

/-- A branch's sum (`costTxn`'s loops). -/
def opsCost : List txn.TxnOpW → Nat
  | [] => 0
  | op :: ops => opCost op + opsCost ops
end

/-- **`costTxn(r)`** (`quota.go:162-174`) over the naturals: the larger branch sum. -/
def txnCost (t : txn.TxnModelW) : Nat := max (opsCost t.thenOps) (opsCost t.elseOps)

/-- **A transaction whose cost fits an `int`** (64 bits): then `costTxn`'s every sum is exact (each
is at most the total). Not a property of the model `TxnModel` alone: a `putIgnVal`'s request value,
which the cost counts, is the wire model's only. -/
def txnCostFits (t : txn.TxnModelW) : Prop := txnCost t < 2 ^ 63

/-- **The requests `Cost` takes** (the `apply.quotaReqOk` kinds), as the cost reads them: a put's
request, a transaction's wire model, a lease grant. -/
inductive QuotaReq where
  | put (o : OpFull)
  | txn (t : txn.TxnModelW)
  | leaseGrant

/-- **`Cost(r)`** (`quota.go:136-147`) over the naturals. -/
def QuotaReq.cost : QuotaReq → Nat
  | .put o => putCost o
  | .txn t => txnCost t
  | .leaseGrant => 64

/-- **A request whose cost fits an `int`**: `Cost`'s answer is then `cost` exactly. -/
def QuotaReq.fits (rm : QuotaReq) : Prop := rm.cost < 2 ^ 63

/-! ## Laws -/

theorem opsCost_eq_sum : ∀ l : List txn.TxnOpW, opsCost l = (l.map opCost).sum
  | [] => rfl
  | op :: ops => by simp only [opsCost, List.map_cons, List.sum_cons, opsCost_eq_sum ops]

/-- A prefix's sum (`costTxn`'s loop invariant) is at most the branch's. -/
theorem opsCost_take_le (l : List txn.TxnOpW) (k : Nat) :
    ((l.take k).map opCost).sum ≤ opsCost l := by
  rw [opsCost_eq_sum]
  conv => rhs; rw [← List.take_append_drop k l]
  simp only [List.map_append, List.sum_append]
  omega

/-- The next prefix's sum. -/
theorem opsCost_take_succ (l : List txn.TxnOpW) (k : Nat) (op : txn.TxnOpW) (h : l[k]? = some op) :
    ((l.take (k + 1)).map opCost).sum = ((l.take k).map opCost).sum + opCost op := by
  rw [List.take_add_one, h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

/-- An element's cost is at most its branch's. -/
theorem opCost_le_of_mem : ∀ {l : List txn.TxnOpW} {op : txn.TxnOpW}, op ∈ l → opCost op ≤ opsCost l
  | _ :: _, _, .head _ => by simp only [opsCost]; omega
  | _ :: _, _, .tail _ h => by have := opCost_le_of_mem h; simp only [opsCost]; omega

theorem putTxnOp_hasPut (o : OpFull) : apply.txnOpHasPut (txn.putTxnOp o) = true := by
  unfold txn.putTxnOp
  split
  · rfl
  · split <;> rfl

mutual
/-- **An operation costs iff it has a put.** -/
theorem opCost_pos_iff : ∀ op : txn.TxnOpW, 0 < opCost op ↔ apply.txnOpHasPut op.toOp = true
  | .put o => by
    simp only [opCost, putCost, txn.TxnOpW.toOp, putTxnOp_hasPut, iff_true]
    omega
  | .get o => by simp [opCost, txn.TxnOpW.toOp, apply.txnOpHasPut]
  | .delete o => by simp [opCost, txn.TxnOpW.toOp, apply.txnOpHasPut]
  | .txn cs ts es => by
    simp only [opCost, txn.TxnOpW.toOp, apply.txnOpHasPut, Bool.or_eq_true,
      ← opsCost_pos_iff ts, ← opsCost_pos_iff es]
    omega

/-- **Operations cost iff one has a put.** -/
theorem opsCost_pos_iff : ∀ ops : List txn.TxnOpW,
    0 < opsCost ops ↔ apply.txnOpsHasPut (txn.TxnOpW.toOps ops) = true
  | [] => by simp [opsCost, txn.TxnOpW.toOps, apply.txnOpsHasPut]
  | op :: ops => by
    simp only [opsCost, txn.TxnOpW.toOps, apply.txnOpsHasPut, Bool.or_eq_true,
      ← opCost_pos_iff op, ← opsCost_pos_iff ops]
    omega
end

/-- **A transaction costs iff it has a put** (either branch, any depth): `Cost > 0 ↔ txnHasPut`. -/
theorem txnCost_pos_iff (t : txn.TxnModelW) : 0 < txnCost t ↔ apply.txnHasPut t.toModel = true := by
  simp only [txnCost, apply.txnHasPut, txn.TxnModelW.toModel, Bool.or_eq_true,
    ← opsCost_pos_iff]
  omega

/-- **The capped applier's test, decided by the model** (the derivation step 3 uses): when the
transaction fits (`txnCostFits`, the proposed `rqOk .txn` clause), `Cost`'s answer `c` at its wire model
(`storage.BackendQuota.Cost.spec`'s post) is positive iff the transaction has a put. -/
theorem cost_answer_pos_iff {tw : txn.TxnModelW} {c : w64} (hfit : txnCostFits tw)
    (hc : (QuotaReq.txn tw).fits → sint.Z c = ((QuotaReq.txn tw).cost : Int)) :
    0 < sint.Z c ↔ apply.txnHasPut tw.toModel = true := by
  rw [← txnCost_pos_iff, hc hfit]
  simp only [QuotaReq.cost]
  omega

/-- **A bound on the cost from a bound on the encoding** (the arithmetic of the producer, STEP2.md §3):
a transaction whose cost is at most `64` per byte of an encoding of at most `n < 2 ^ 56` bytes fits. -/
theorem txnCostFits_of_le {t : txn.TxnModelW} {n : Nat} (h : txnCost t ≤ 64 * n) (hn : n < 2 ^ 56) :
    txnCostFits t := by
  unfold txnCostFits; omega

end storage

end EtcdGrove
end Perennial
