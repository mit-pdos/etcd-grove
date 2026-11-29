/-
**The range-end vocabulary of the `_dist` axioms** (nomode N1b-4, 2026-11-28): definitions no proved
statement of the in-process server and client uses any more, kept unchanged for the etcd_safe lead's
`_dist` contracts until their N5 restatement: `txnNoZeroEnd` (`Txn_CommitOn_dist`'s premise) and
`irrWireOf` (the admin contracts' `adminRepliedD`, `AuthViewDist.lean`), with `irrNoZeroEnd`,
`txnOpNoZeroEnd`, `txnOpsNoZeroEnd` that they are written in. Until N1b-4 `irrWireOf` was
`proto.MarshalIRR.spec`'s post, which now decodes to the request itself (`irrWireOf_of_eq`).
-/
module

public import Spec.google_golang_org.protobuf.proto.MarshalIRR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

mutual
/-- No range end of the operation (a get's, a delete's, a nested transaction's comparisons' and
operations') is `[0]`. -/
def txnOpNoZeroEnd : TxnOp → Prop
  | .get o => o.base.rangeEnd ≠ [W8 0]
  | .delete o => o.base.rangeEnd ≠ [W8 0]
  | .txn cs ts es => (∀ c ∈ cs, c.rangeEnd ≠ [W8 0]) ∧ txnOpsNoZeroEnd ts ∧ txnOpsNoZeroEnd es
  | _ => True

def txnOpsNoZeroEnd : List TxnOp → Prop
  | [] => True
  | op :: ops => txnOpNoZeroEnd op ∧ txnOpsNoZeroEnd ops
end

/-- No range end of the request's KV requests is `[0]`. -/
def irrNoZeroEnd (rq : apply.IRRModel) : Prop :=
  (∀ o, rq.range = some o → o.base.rangeEnd ≠ [W8 0]) ∧
  (∀ o, rq.deleteRange = some o → o.base.rangeEnd ≠ [W8 0]) ∧
  (∀ t, rq.txn = some t →
    (∀ c ∈ t.cmps, c.rangeEnd ≠ [W8 0]) ∧ txnOpsNoZeroEnd t.thenOps ∧ txnOpsNoZeroEnd t.elseOps)

/-- `rq'` has `rq`'s id, header and kind, and is `rq` when no range end is `[0]`. -/
def irrWireOf (rq rq' : apply.IRRModel) : Prop :=
  rq'.id = rq.id ∧ rq'.header = rq.header ∧ apply.dispatchKind rq' = apply.dispatchKind rq ∧
    (irrNoZeroEnd rq → rq' = rq)

/-- The request itself is what `irrWireOf` allows. -/
theorem irrWireOf_of_eq (rq rq' : apply.IRRModel) (h : rq' = rq) : irrWireOf rq rq' := by
  subst h; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem irrNoZeroEnd_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    irrNoZeroEnd (apply.withHeader rq hm) ↔ irrNoZeroEnd rq := Iff.rfl

/-- `irrWireOf`'s request is the stamped one when no range end is `[0]`. -/
theorem irrWireOf_eq (rq rq' : apply.IRRModel) (hm : apply.HeaderModel)
    (hw : irrWireOf (apply.withHeader rq hm) rq') (hz : irrNoZeroEnd rq) :
    rq' = apply.withHeader rq hm :=
  hw.2.2.2 hz

/-- An admin request (no KV field) has no range end `[0]`. -/
theorem irrNoZeroEnd_admin (rq : apply.IRRModel) (h1 : rq.range = none)
    (h2 : rq.deleteRange = none) (h3 : rq.txn = none) : irrNoZeroEnd rq := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ h <;> simp_all

/-- No range end of a transaction's comparisons and operations is `[0]`. -/
def txnNoZeroEnd (t : TxnModel) : Prop :=
  (∀ c ∈ t.cmps, c.rangeEnd ≠ [W8 0]) ∧ txnOpsNoZeroEnd t.thenOps ∧ txnOpsNoZeroEnd t.elseOps

end EtcdGrove
end Perennial
