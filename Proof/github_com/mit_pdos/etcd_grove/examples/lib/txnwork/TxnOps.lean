/-
Lean-first (no Rocq counterpart).

# txnwork: the client's transaction operations of an input (kvscw, #84, 2026-12-06)

`callTxn` builds `If(cmpsFor(cmps)).Then(opsOf(..then)).Else(opsOf(..else))`: the builder's
`Then`/`Else` take the `Op` trees `opsOf` returns (`opTL`) with the transaction operations they
stand for (`OpT.txnOps ... = some ops`). Here: every operation `Gen` draws (`opOkG`: a put with
`IgnValue` has no value; a get reads at revision `0`) has one, nested transactions' at any depth
(`opTL_txnOps_isSome`, by the nesting measure `msr`), so the builder's model is `txnOfIn x`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RangeRefine

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client

section pure
variable [GooseExts]

/-- Every transaction operation of an input, its nodes' included. -/
def allOpsL (x : InM) : List TOp := x.thn ++ x.els ++ x.subs.flatMap (fun n => n.thn ++ n.els)

/-- A nested transaction's operations are the input's. -/
theorem nodeTx_ops_sub (x : InM) (fr s : Int) :
    ∀ op ∈ (nodeTxL x fr s).thn ++ (nodeTxL x fr s).els, op ∈ allOpsL x := by
  intro op hop
  unfold nodeTxL at hop
  split at hop
  · simp only at hop
    by_cases hlt : s.toNat < x.subs.length
    · have hn : x.subs.getD s.toNat ⟨[], [], []⟩ ∈ x.subs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      unfold allOpsL
      apply List.mem_append_right
      exact List.mem_flatMap.2 ⟨_, hn, hop⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hop
      simp at hop
  · simp at hop

/-- A put `Gen` draws has its transaction operation. -/
theorem txnOpOf_put (k v : GoString) (ign : w64) (h : ign &&& W64 1 ≠ W64 0 → v = []) :
    (txnOpOf (opPutModel k v (putOptsM ign))).isSome := by
  unfold putOptsM
  by_cases h1 : ign &&& W64 1 = W64 0 <;> by_cases h2 : ign &&& W64 2 = W64 0
  all_goals simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
  all_goals simp [opFold, op_simps, withIgnoreValueM, withIgnoreLeaseM, txnOpOf]
  all_goals first | exact h h1 | (have := h h1; simp [this])

theorem txnOpOf_get (k e : GoString) (o : ROpt) :
    (txnOpOf (opGetModel k (rangeOptsM e o))).isSome := by
  unfold txnOpOf; rw [getModel_t, getModel_rev]; simp

theorem txnOpOf_del (k e : GoString) : (txnOpOf (opDeleteModel k (delOptsM e))).isSome := by
  unfold txnOpOf; rw [delModel_t]; simp

/-- **Every operation `Gen` draws has its transaction operation**, nested ones' at any depth. -/
theorem opTL_txnOps_isSome (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) :
    ∀ (n : Nat) (fr : Int), msr x fr true = n → ∀ ops : List TOp, (∀ op ∈ ops, op ∈ allOpsL x) →
      (OpT.txnOps (ops.map (opTL x fr))).isSome := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr hn ops hops
  induction ops with
  | nil => simp [OpT.txnOps]
  | cons op ops ih =>
    have hops' : ∀ o ∈ ops, o ∈ allOpsL x := fun o h => hops o (List.mem_cons_of_mem _ h)
    have hrest := ih hops'
    have hg := hok op (hops op List.mem_cons_self)
    have hone : (opTL x fr op).txnOp.isSome := by
      by_cases k1 : op.Kind' = W64 1
      · rw [opTL_put x fr op k1]
        simp only [OpT.txnOp]
        apply txnOpOf_put
        have := (hg.2.2.2.1 k1).2
        unfold ignValOkG at this
        intro hb; have h3 := this.2.2; rw [if_pos hb] at h3; exact h3
      by_cases k2 : op.Kind' = W64 2
      · rw [opTL_del x fr op k2]; simp only [OpT.txnOp]; exact txnOpOf_del _ _
      by_cases k0 : op.Kind' = W64 0
      · rw [opTL_get x fr op k0]; simp only [OpT.txnOp]; exact txnOpOf_get _ _ _
      rw [opTL_txn x fr op k1 k2 k0]
      obtain ⟨t, ht⟩ : ∃ t, t = nodeTxL x fr (sint.Z op.Sub') := ⟨_, rfl⟩
      rw [← ht]
      have hsub := nodeTx_ops_sub x fr (sint.Z op.Sub')
      rw [← ht] at hsub
      have hbr : ∀ l : List TOp, (l = t.thn ∨ l = t.els) →
          (OpT.txnOps (l.map (opTL x t.idx))).isSome := by
        intro l hl
        by_cases he : t.thn = [] ∧ t.els = []
        · rcases hl with rfl | rfl
          · rw [he.1]; simp [OpT.txnOps]
          · rw [he.2]; simp [OpT.txnOps]
        have hlt : msr x t.idx true < n := by
          rw [← hn, ht]
          apply msr_nodeTx
          intro _
          rw [← ht]
          by_cases h1 : t.thn = []
          · right; intro h2; exact he ⟨h1, h2⟩
          · left; exact h1
        apply IH _ hlt t.idx rfl l
        intro o ho
        apply hsub
        rcases hl with rfl | rfl
        · exact List.mem_append_left _ ho
        · exact List.mem_append_right _ ho
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hbr t.thn (Or.inl rfl))
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hbr t.els (Or.inr rfl))
      simp only [OpT.txnOp, ha, hb, Option.isSome_some]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hone
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hrest
    simp only [List.map_cons, OpT.txnOps, ha, hb, Option.isSome_some]

/-- The transaction operations of a branch `ops` of the transaction at place `fr` (`[]` if one has
none, which `opTL_txnOps_isSome` excludes for an input `Gen` draws). -/
def txnOpsL (x : InM) (fr : Int) (ops : List TOp) : List TxnOp :=
  (OpT.txnOps (ops.map (opTL x fr))).getD []

theorem txnOpsL_eq (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) (ops : List TOp)
    (hops : ∀ op ∈ ops, op ∈ allOpsL x) :
    OpT.txnOps (ops.map (opTL x fr)) = some (txnOpsL x fr ops) := by
  have h := opTL_txnOps_isSome x hok _ fr rfl ops hops
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  unfold txnOpsL; rw [ha]; rfl

/-- **The transaction `callTxn` builds for the input `x`**: its comparisons (`cmpM`), its branches'
transaction operations. -/
def txnOfIn (x : InM) : TxnModel :=
  { cmps := x.cmps.map cmpM, thenOps := txnOpsL x (-1) x.thn, elseOps := txnOpsL x (-1) x.els }

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
