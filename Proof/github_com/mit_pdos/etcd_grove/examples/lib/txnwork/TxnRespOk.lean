/-
Lean-first (no Rocq counterpart).

# txnwork: a reply answering `callTxn`'s request has `txnRes`'s kinds (kvscw, #84, 2026-12-06)

`txn.Commit.spec`'s reply answers the request (`opRespsRel false` of the branch's wire operations,
`txnWireOf (txnOfIn x)`), so each response is of its operation's kind, nested ones too: `RespsOk`,
what `txnRes.spec` takes (`respsOk_of_rel`, by the nesting measure as `opTL_txnOps_isSome`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnResDefs
public import Proof.go_etcd_io.etcd.client.v3.KVService

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client

section pure
variable [GooseExts]

theorem respsOk_cons (x : InM) (idx : Int) (o : TOp) (ops : List TOp) :
    ∀ (k : Nat) (ms : List OpRespM), RespsOk x idx (o :: ops) (k + 1) ms ↔ RespsOk x idx ops k ms
  | k, [] => by simp [RespsOk]
  | k, m :: ms => by
    have ih := respsOk_cons x idx o ops (k + 1) ms
    simp only [RespsOk, List.getD_cons_succ, ih]

/-- The branch's transaction operations, one by one. -/
theorem txnOpsL_cons (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) (op : TOp)
    (ops : List TOp) (hops : ∀ o ∈ op :: ops, o ∈ allOpsL x) :
    ∃ a, (opTL x fr op).txnOp = some a ∧ txnOpsL x fr (op :: ops) = a :: txnOpsL x fr ops := by
  have h1 := txnOpsL_eq x hok fr (op :: ops) hops
  have h2 := txnOpsL_eq x hok fr ops (fun o h => hops o (List.mem_cons_of_mem _ h))
  simp only [List.map_cons, OpT.txnOps, h2] at h1
  cases ha : (opTL x fr op).txnOp with
  | none => rw [ha] at h1; cases h1
  | some a =>
    rw [ha] at h1
    simp only [Option.some.injEq] at h1
    exact ⟨a, rfl, h1.symm⟩

/-- **A reply answering the request has `txnRes`'s kinds** (see the file header). -/
theorem respsOk_of_rel (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) :
    ∀ (n : Nat) (fr : Int), msr x fr true = n → ∀ (ops : List TOp), (∀ op ∈ ops, op ∈ allOpsL x) →
      ∀ (rs : List TxnOpResult) (ms : List OpRespM),
        opRespsRel false ((txnOpsL x fr ops).map opWire) rs ms → RespsOk x fr ops 0 ms := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr hn ops hops
  induction ops with
  | nil =>
    intro rs ms h
    have he : txnOpsL x fr [] = [] := by
      have := txnOpsL_eq x hok fr [] (by simp); simp [OpT.txnOps] at this; exact this.symm
    rw [he] at h
    cases rs <;> cases ms <;> simp [opRespsRel] at h
    simp [RespsOk]
  | cons op ops ih =>
    intro rs ms h
    obtain ⟨a, ha, hl⟩ := txnOpsL_cons x hok fr op ops hops
    rw [hl] at h
    have hops' : ∀ o ∈ ops, o ∈ allOpsL x := fun o h => hops o (List.mem_cons_of_mem _ h)
    cases rs with
    | nil => cases ms <;> simp [opRespsRel] at h
    | cons r rs =>
    cases ms with
    | nil => simp [opRespsRel] at h
    | cons m ms =>
    simp only [List.map_cons, opRespsRel] at h
    obtain ⟨hr, hrest⟩ := h
    refine ⟨?_, (respsOk_cons x fr op ops 0 ms).2 (ih hops' rs ms hrest)⟩
    simp only [List.getD_cons_zero]
    by_cases k1 : op.Kind' = W64 1
    · cases m <;> simp [RespOk, k1]
    by_cases k2 : op.Kind' = W64 2
    · rw [opTL_del x fr op k2] at ha
      simp only [OpT.txnOp] at ha
      unfold txnOpOf at ha
      rw [delModel_t] at ha
      simp only [show (W64 3 : w64) ≠ W64 1 by decide, show (W64 3 : w64) ≠ W64 2 by decide,
        ↓reduceIte, Option.some.injEq] at ha
      subst ha
      cases r <;> cases m <;> simp [opWire, opRespRel] at hr
      simp [RespOk, k2]
    by_cases k0 : op.Kind' = W64 0
    · rw [opTL_get x fr op k0] at ha
      simp only [OpT.txnOp] at ha
      unfold txnOpOf at ha
      rw [getModel_t, getModel_rev] at ha
      simp only [↓reduceIte, Option.some.injEq] at ha
      subst ha
      cases r <;> cases m <;> simp [opWire, opRespRel] at hr
      simp [RespOk, k0]
    -- a nested transaction
    rw [opTL_txn x fr op k1 k2 k0] at ha
    obtain ⟨t, ht⟩ : ∃ t, t = nodeTxL x fr (sint.Z op.Sub') := ⟨_, rfl⟩
    rw [← ht] at ha
    have hsub := nodeTx_ops_sub x fr (sint.Z op.Sub')
    rw [← ht] at hsub
    have hT : ∀ o ∈ t.thn, o ∈ allOpsL x := fun o h => hsub o (List.mem_append_left _ h)
    have hE : ∀ o ∈ t.els, o ∈ allOpsL x := fun o h => hsub o (List.mem_append_right _ h)
    have eT := txnOpsL_eq x hok t.idx t.thn hT
    have eE := txnOpsL_eq x hok t.idx t.els hE
    simp only [OpT.txnOp, eT, eE, Option.some.injEq] at ha
    subst ha
    simp only [opWire, attach_map_pat] at hr
    cases r with
    | txn ok rs' =>
      cases m with
      | txn rev ok' ms' =>
        simp only [opRespRel] at hr
        obtain ⟨hok', hbr⟩ := hr
        subst hok'
        simp only [RespOk, ← ht]
        right
        refine ⟨k0, k2, ?_⟩
        by_cases he : t.thn = [] ∧ t.els = []
        · cases ok' <;> simp only [branchL, Bool.false_eq_true, ↓reduceIte, ite_true] at hbr ⊢
          · rw [he.2] at hbr ⊢
            have : txnOpsL x t.idx [] = [] := by
              have := txnOpsL_eq x hok t.idx [] (by simp); simp [OpT.txnOps] at this; exact this.symm
            rw [this] at hbr
            cases rs' <;> cases ms' <;> simp [opRespsRel] at hbr
            simp [RespsOk]
          · rw [he.1] at hbr ⊢
            have : txnOpsL x t.idx [] = [] := by
              have := txnOpsL_eq x hok t.idx [] (by simp); simp [OpT.txnOps] at this; exact this.symm
            rw [this] at hbr
            cases rs' <;> cases ms' <;> simp [opRespsRel] at hbr
            simp [RespsOk]
        have hlt : msr x t.idx true < n := by
          rw [← hn, ht]
          apply msr_nodeTx
          intro _
          rw [← ht]
          by_cases h1 : t.thn = []
          · right; intro h2; exact he ⟨h1, h2⟩
          · left; exact h1
        cases ok'
        · simp only [branchL, Bool.false_eq_true, ↓reduceIte] at hbr ⊢
          exact IH _ hlt t.idx rfl t.els hE rs' ms' hbr
        · simp only [branchL, ↓reduceIte] at hbr ⊢
          exact IH _ hlt t.idx rfl t.thn hT rs' ms' hbr
      | _ => simp [opRespRel] at hr
    | _ => cases m <;> simp [opRespRel] at hr

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
