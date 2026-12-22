/-
Lean-first (no Rocq counterpart).

# txnwork: the client's operation trees of a transaction's operations (kv scw, 2026-12-06)

`opOf(in, from, op)` builds the client's `Op` of a transaction operation `op` of the transaction at
place `from` (`nodeTx`'s): `OpPut` with `putOpts`, `OpDelete` with `delOpts`, `OpGet` with
`rangeOpts`, or for a nested transaction `OpTxn` of its node's comparisons (`cmpsFor`) and branches
(`opsOf`, at the node's place). `opTL x fr op` is that `Op`'s tree (`OpT`, `InvEtcdTxnOwn.lean`),
by recursion on the nesting (`nodeTxL` refers only to a later node: `msr`). The options never make
the client's constructors panic (`opTL_*_ok`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps
public import Proof.go_etcd_io.etcd.cache.v3.InvEtcdTxnOwn

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- **The client's `Op` tree of the transaction operation `op` at place `fr`** (`opOf`). -/
def opTL (x : InM) (fr : Int) (op : TOp) : OpT :=
  if op.Kind' = W64 1 then .leaf (opPutModel op.Key' op.Val' (putOptsM op.Ign'))
  else if op.Kind' = W64 2 then .leaf (opDeleteModel op.Key' (delOptsM op.End'))
  else if op.Kind' = W64 0 then .leaf (opGetModel op.Key' (rangeOptsM op.End' op.Opt'))
  else
    .txn OpFull.txnInit ((nodeTxL x fr (sint.Z op.Sub')).cmps.map cmpM)
      ((nodeTxL x fr (sint.Z op.Sub')).thn.attach.map fun ⟨o, _⟩ =>
        opTL x (nodeTxL x fr (sint.Z op.Sub')).idx o)
      ((nodeTxL x fr (sint.Z op.Sub')).els.attach.map fun ⟨o, _⟩ =>
        opTL x (nodeTxL x fr (sint.Z op.Sub')).idx o)
termination_by msr x fr true
decreasing_by
  all_goals first
    | exact msr_nodeTx x fr _ true (fun _ => Or.inl (List.ne_nil_of_mem ‹_›))
    | exact msr_nodeTx x fr _ true (fun _ => Or.inr (List.ne_nil_of_mem ‹_›))

theorem attach_map_pat {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun ⟨o, _⟩ => f o) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1

/-- A nested transaction's tree: its node's comparisons and branches, at the node's place. -/
theorem opTL_txn (x : InM) (fr : Int) (op : TOp) (h1 : op.Kind' ≠ W64 1) (h2 : op.Kind' ≠ W64 2)
    (h0 : op.Kind' ≠ W64 0) :
    opTL x fr op = .txn OpFull.txnInit ((nodeTxL x fr (sint.Z op.Sub')).cmps.map cmpM)
      ((nodeTxL x fr (sint.Z op.Sub')).thn.map (opTL x (nodeTxL x fr (sint.Z op.Sub')).idx))
      ((nodeTxL x fr (sint.Z op.Sub')).els.map (opTL x (nodeTxL x fr (sint.Z op.Sub')).idx)) := by
  rw [opTL]
  simp only [h1, h2, h0, ↓reduceIte]
  rw [attach_map_pat, attach_map_pat]

theorem opTL_put (x : InM) (fr : Int) (op : TOp) (h1 : op.Kind' = W64 1) :
    opTL x fr op = .leaf (opPutModel op.Key' op.Val' (putOptsM op.Ign')) := by
  rw [opTL]; simp only [h1, ↓reduceIte]

theorem opTL_del (x : InM) (fr : Int) (op : TOp) (h2 : op.Kind' = W64 2) :
    opTL x fr op = .leaf (opDeleteModel op.Key' (delOptsM op.End')) := by
  rw [opTL]; simp only [h2, ↓reduceIte, show W64 2 ≠ W64 1 by decide]

theorem opTL_get (x : InM) (fr : Int) (op : TOp) (h0 : op.Kind' = W64 0) :
    opTL x fr op = .leaf (opGetModel op.Key' (rangeOptsM op.End' op.Opt')) := by
  rw [opTL]
  simp only [h0, ↓reduceIte, show W64 0 ≠ W64 1 by decide, show W64 0 ≠ W64 2 by decide]

/-! ## The options never make a constructor panic -/

theorem endOptsM_cases (e : GoString) :
    endOptsM e = [withFromKeyM] ∨ endOptsM e = [] ∨ endOptsM e = [withRangeM e] := by
  unfold endOptsM
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem rangeOptsM_ok (e : GoString) (o : ROpt) : ¬ opGetPanics (rangeOptsM e o) := by
  unfold opGetPanics rangeOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;>
    by_cases hl : 0 < sint.Z o.Limit' <;> cases hk : o.KeysOnly' <;>
    simp [hl, opFold, op_simps, withKeysOnlyM]

theorem getModel_t (k e : GoString) (o : ROpt) : (opGetModel k (rangeOptsM e o)).t = W64 1 := by
  unfold rangeOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;>
    by_cases hl : 0 < sint.Z o.Limit' <;> cases hk : o.KeysOnly' <;>
    simp [hl, opFold, op_simps, withKeysOnlyM]

theorem putOptsM_ok (k v : GoString) (ign : w64) : ¬ (opPutModel k v (putOptsM ign)).putPanics := by
  unfold OpFull.putPanics putOptsM
  repeat' split
  all_goals simp [opFold, op_simps, withIgnoreValueM, withIgnoreLeaseM]

theorem putModel_t (k v : GoString) (ign : w64) : (opPutModel k v (putOptsM ign)).t = W64 2 := by
  unfold putOptsM
  repeat' split
  all_goals simp [opFold, op_simps, withIgnoreValueM, withIgnoreLeaseM]

theorem delOptsM_ok (k e : GoString) : ¬ opDeletePanics k (delOptsM e) := by
  unfold opDeletePanics opGetPanics OpFull.deletePanics delOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;> simp [opFold, op_simps]

theorem delModel_t (k e : GoString) : (opDeleteModel k (delOptsM e)).t = W64 3 := by
  unfold delOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;> simp [opFold, op_simps]

/-- `prevOpts`'s options fold as their options, then `WithPrevKV()` when `prev`. -/
theorem opFold_prevOpts (gs : List (OpFull → OpFull)) (prev : Bool) (o : OpFull) :
    opFold (prevOptsM gs prev) o = if prev then withPrevKVM (opFold gs o) else opFold gs o := by
  unfold prevOptsM opFold
  cases prev <;> simp [List.foldl_append]

theorem putOptsM_prev_ok (k v : GoString) (ign : w64) (prev : Bool) :
    ¬ (opPutModel k v (prevOptsM (putOptsM ign) prev)).putPanics := by
  have h := putOptsM_ok k v ign
  unfold opPutModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · simpa [withPrevKVM, OpFull.putPanics] using h

theorem putModel_prev_t (k v : GoString) (ign : w64) (prev : Bool) :
    (opPutModel k v (prevOptsM (putOptsM ign) prev)).t = W64 2 := by
  have h := putModel_t k v ign
  unfold opPutModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · simpa [withPrevKVM] using h

theorem delModel_prevKV (k e : GoString) : (opDeleteModel k (delOptsM e)).base.prevKV = false := by
  unfold delOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;> simp [opFold, op_simps]

theorem delOptsM_prev_ok (k e : GoString) (prev : Bool) :
    ¬ opDeletePanics k (prevOptsM (delOptsM e) prev) := by
  have h := delOptsM_ok k e
  unfold opDeletePanics opGetPanics opDeleteModel at h ⊢
  rw [opFold_prevOpts, opFold_prevOpts]
  cases prev
  · exact h
  · simpa [withPrevKVM, OpFull.deletePanics] using h

theorem delModel_prev_t (k e : GoString) (prev : Bool) :
    (opDeleteModel k (prevOptsM (delOptsM e) prev)).t = W64 3 := by
  have h := delModel_t k e
  unfold opDeleteModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · simpa [withPrevKVM] using h

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
