/-
**What the capped applier refuses, as a function of the request** (#89 step 3, the pure part, ported 2026-12-23):
`cappedRefuses`, the decided form of "a put, a grant, or a transaction whose `Cost` is positive"
(`server/etcdserver/apply/capped.go:33-46`), beside `AlarmMask`'s `cappedRejectsRq`. `Cost` sums in Go's `int`, so it
is the model's cost only for a transaction that fits (`rqTxnFits`); every decoded request does
(`TxnCostBound.lean`). Pure; nothing uses it yet: `chainStep`/`chainLog`/`chainTable`'s capped arms do once
they are exact for transactions. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmMask

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

namespace apply

/-- **The request's wire transaction fits the quota's `int`** (`storage.txnCostFits`: its cost below
`2 ^ 63`, so `Cost` computes it exactly; #89 step 3, `rqOk .txn`'s clause). -/
def rqTxnFits (rq : IRRModel) : Prop := ∀ tw, rq.txnW = some tw → storage.txnCostFits tw

/-- `rqTxnFits`, decided (`chainLog`'s capped arm). -/
def rqTxnFitsB (rq : IRRModel) : Bool :=
  match rq.txnW with
  | some tw => decide (storage.txnCost tw < 2 ^ 63)
  | none => true

theorem rqTxnFitsB_iff (rq : IRRModel) : rqTxnFitsB rq = true ↔ rqTxnFits rq := by
  unfold rqTxnFitsB rqTxnFits storage.txnCostFits
  cases rq.txnW <;> simp

/-- **What the capped applier refuses, as a function** (`chainLog`/`chainTable`'s capped arm, #89 step 3): a request
`cappedRejectsRq` refuses whose `Cost` is exact (`rqTxnFitsB`; every committed transaction's, `rqOk .txn`). A
transaction that does not fit is the inner chain's in the function and either in the relation (`chainStep`). -/
def cappedRefuses (rq : IRRModel) : Bool := cappedRejects (dispatchKind rq) || (cappedRejectsRq rq && rqTxnFitsB rq)

theorem cappedRejectsRq_of_refuses {rq : IRRModel} (h : cappedRefuses rq = true) : cappedRejectsRq rq = true := by
  unfold cappedRefuses at h
  cases hk : cappedRejects (dispatchKind rq)
  · rw [hk] at h; simp at h; exact h.1
  · exact cappedRejectsRq_of_kind hk

/-- A request other than a transaction is refused by the capped applier iff its kind is (`cappedRejects`). -/
theorem cappedRejectsRq_of_ne_txn {rq : IRRModel} (hk : cappedRejects (dispatchKind rq) = false)
    (ht : dispatchKind rq ≠ .txn) : cappedRejectsRq rq = false := by
  unfold cappedRejectsRq; rw [hk]; simp [ht]

/-- For a request that fits, the function is `cappedRejectsRq`. -/
theorem cappedRefuses_of_fits {rq : IRRModel} (h : rqTxnFits rq) : cappedRefuses rq = cappedRejectsRq rq := by
  unfold cappedRefuses
  rw [(rqTxnFitsB_iff rq).2 h, Bool.and_true]
  cases hk : cappedRejects (dispatchKind rq)
  · rfl
  · rw [cappedRejectsRq_of_kind hk, Bool.true_or]

/-- A request the capped applier refuses is a write. -/
theorem writeKind_of_cappedRejectsRq {rq : IRRModel} (h : cappedRejectsRq rq = true) :
    writeKind (dispatchKind rq) := by
  unfold cappedRejectsRq cappedRejects at h
  unfold writeKind
  cases hk : dispatchKind rq <;> simp_all

end apply

end EtcdGrove
end Perennial
