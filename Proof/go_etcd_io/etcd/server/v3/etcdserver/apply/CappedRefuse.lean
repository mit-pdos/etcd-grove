/-
**What the capped applier refuses: the laws** (#89 step 3): the function `chainLog` tests (`cappedRefuses`,
`apply/Chain.lean`, beside `cappedRejectsRq`) against the relation's, for a transaction that fits the quota's `int`
(every decoded request's does, `TxnCostBound.lean`), and that a refused request is a write. Pure. Lean-first (no Rocq
counterpart).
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

/-- A request the capped applier refuses is a write (`cappedRefuses`). -/
theorem writeKind_of_cappedRefuses {rq : IRRModel} (h : cappedRefuses rq = true) : writeKind (dispatchKind rq) :=
  writeKind_of_cappedRejectsRq (cappedRejectsRq_of_refuses h)

end apply

end EtcdGrove
end Perennial
