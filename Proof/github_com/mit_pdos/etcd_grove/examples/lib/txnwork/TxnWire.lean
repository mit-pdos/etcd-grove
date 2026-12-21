/-
Lean-first (no Rocq counterpart).

# txnwork: the transaction `callTxn` sends, on the wire (kvscw, #84, 2026-12-06)

The server's model of the transaction `callTxn` builds for a generated input `x` is
`txnWireOf (txnOfIn x)`: its branches are `wOpsL x (-1) x.thn`/`x.els`, each operation's wire model
`wOne` (a put's `putTxnOp`, a delete's `delW`, a range's `rangeW`, a nested transaction's
comparisons and branches at its node's place; `wOpsL_cons`), and the handler's check reads them as
`reqL` (`txnReqOp`). Here: the check's first part (`checkTxnRequest` at `--max-txn-ops`) passes on
every generated input (`txnCheck_genIn`: `GenShape` has the model's `tooManyOps` false, and the
workload's keys are not empty), so the handler refuses a generated input only for a key written twice
(`txnRefusal_genIn`). Heap-free; a defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnRespOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxLemmas
public import Proof.go_etcd_io.etcd.client.v3.TxnRefusal

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-! ## The wire operations -/

/-- The server's model of a branch `ops` of the transaction at place `fr`. -/
def wOpsL (x : InM) (fr : Int) (ops : List TOp) : List TxnOp := (txnOpsL x fr ops).map opWire

/-- The server's model of one operation `op` of the transaction at place `fr`. -/
def wOne (x : InM) (fr : Int) (op : TOp) : TxnOp :=
  if op.Kind' = W64 1 then txn.putTxnOp (putWireOf (opPutModel op.Key' op.Val' (putOptsM op.Ign')))
  else if op.Kind' = W64 2 then .delete (delW op.Key' op.End')
  else if op.Kind' = W64 0 then .get (rangeW op.Key' op.End' op.Opt')
  else .txn ((nodeTxL x fr (sint.Z op.Sub')).cmps.map cmpM)
    (wOpsL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn)
    (wOpsL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els)

theorem wOpsL_nil (x : InM) (fr : Int) : wOpsL x fr [] = [] := by
  simp [wOpsL, txnOpsL, OpT.txnOps]

/-- **The branch's wire operations, one by one.** -/
theorem wOpsL_cons (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) (op : TOp)
    (ops : List TOp) (hops : ∀ o ∈ op :: ops, o ∈ allOpsL x) :
    wOpsL x fr (op :: ops) = wOne x fr op :: wOpsL x fr ops := by
  obtain ⟨a, ha, he⟩ := txnOpsL_cons x hok fr op ops hops
  unfold wOpsL
  rw [he, List.map_cons]
  congr 1
  unfold wOne
  by_cases k1 : op.Kind' = W64 1
  · rw [opTL_put x fr op k1] at ha
    simp only [OpT.txnOp] at ha
    rw [if_pos k1, ← leafWire_txnOpOf _ _ ha]
    unfold leafWire
    rw [putModel_t]
    simp
  rw [if_neg k1]
  by_cases k2 : op.Kind' = W64 2
  · rw [opTL_del x fr op k2] at ha
    simp only [OpT.txnOp] at ha
    rw [if_pos k2, ← leafWire_txnOpOf _ _ ha]
    unfold leafWire
    rw [delModel_t]
    simp
  rw [if_neg k2]
  by_cases k0 : op.Kind' = W64 0
  · rw [opTL_get x fr op k0] at ha
    simp only [OpT.txnOp] at ha
    rw [if_pos k0, ← leafWire_txnOpOf _ _ ha]
    unfold leafWire
    rw [getModel_t]
    simp
  rw [if_neg k0]
  rw [opTL_txn x fr op k1 k2 k0] at ha
  have hsub := nodeTx_ops_sub x fr (sint.Z op.Sub')
  have h1 := txnOpsL_eq x hok (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn
    (fun o h => hsub o (List.mem_append_left _ h))
  have h2 := txnOpsL_eq x hok (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els
    (fun o h => hsub o (List.mem_append_right _ h))
  simp only [OpT.txnOp, h1, h2, Option.some.injEq] at ha
  subst ha
  rw [opWire_txn]
  rfl

theorem wOpsL_length (x : InM) (hok : ∀ op ∈ allOpsL x, opOkG op) (fr : Int) :
    ∀ ops : List TOp, (∀ o ∈ ops, o ∈ allOpsL x) → (wOpsL x fr ops).length = ops.length
  | [], _ => by rw [wOpsL_nil]; rfl
  | op :: ops, hops => by
    rw [wOpsL_cons x hok fr op ops hops, List.length_cons, List.length_cons,
      wOpsL_length x hok fr ops (fun o h => hops o (List.mem_cons_of_mem _ h))]

/-- The server's model of the transaction `callTxn` sends. -/
theorem txnWireOf_txnOfIn (x : InM) :
    txnWireOf (txnOfIn x) =
      { cmps := x.cmps.map cmpM, thenOps := wOpsL x (-1) x.thn, elseOps := wOpsL x (-1) x.els } := rfl

/-- The handler's reading of a branch's wire operations. -/
def reqL (x : InM) (fr : Int) (ops : List TOp) : List v3rpc.ReqOp := (wOpsL x fr ops).map txnReqOp

/-! ## `checkTxnRequest` passes -/

/-- A comparison's key. -/
theorem cmpM_key (c : Cmp) : (cmpM c).key = c.Key' := by
  unfold cmpM cmpBaseM
  repeat' split
  all_goals simp [compareM, cmpKeyM, cmpWithRangeM]

/-- A comparison's range end: `End` (none, `""`, for the key alone). -/
theorem cmpM_end (c : Cmp) : (cmpM c).rangeEnd = c.End' := by
  unfold cmpM
  split
  · rename_i h
    rw [h]
    unfold cmpBaseM
    repeat' split
    all_goals simp [compareM, cmpKeyM]
  · rfl

/-- A put's check reads only its key. -/
theorem putCheck_putTxnOp (o : OpFull) :
    v3rpc.putCheck (putOfOp (txn.putTxnOp o)) = if o.key = [] then some .emptyKey else none := by
  unfold txn.putTxnOp
  by_cases h1 : o.ignoreValue = true <;> by_cases h2 : o.ignoreLease = true <;>
    simp [h1, h2, putOfOp, v3rpc.putCheck, txn.putOpOf]

/-- A workload key is not empty. -/
theorem wks_ne (k : GoString) (h : k ∈ wksL) : k ≠ [] := by
  unfold wksL at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp [keyNameL]

/-- **A generated plain operation passes its check.** -/
theorem opCheck_wOne_leaf (x : InM) (fr : Int) (op : TOp) (hg : opOkG op) (n : Int)
    (h3 : op.Kind' ≠ W64 3) : v3rpc.opCheck n (txnReqOp (wOne x fr op)) = none := by
  obtain ⟨hk0, hk1, hr, hp, hd⟩ := hg
  unfold wOne
  by_cases k1 : op.Kind' = W64 1
  · rw [if_pos k1, txnReqOp_putTxnOp]
    simp only [v3rpc.opCheck]
    rw [putCheck_putTxnOp, putWireOf_putOpts]
    simp [txn.putOpOf, wks_ne _ (hp k1).1]
  rw [if_neg k1]
  by_cases k2 : op.Kind' = W64 2
  · rw [if_pos k2]
    simp only [txnReqOp, v3rpc.opCheck, v3rpc.deleteCheck]
    rw [(deleteWireOf_delOpts op.Key' op.End' (wks_ne _ (hd k2).1)).1]
    simp [wks_ne _ (hd k2).1]
  rw [if_neg k2]
  by_cases k0 : op.Kind' = W64 0
  · rw [if_pos k0]
    simp only [txnReqOp, v3rpc.opCheck]
    have hkne := wks_ne _ (hr k0).1
    obtain ⟨hT0, hT1, hO0, hO1, -, -, -⟩ := (hr k0).2.2
    rw [rangeW_eq _ _ _ hkne]
    have hs0 : 0 ≤ sint.Z (sortOrdM op.Opt') ∧ sint.Z (sortOrdM op.Opt') < 3 := by
      unfold sortOrdM; split
      · simp
      · exact ⟨hO0, hO1⟩
    have hs := (w32_small (sortOrdM op.Opt') hs0.1 (by omega)).1
    have ht := (w32_small op.Opt'.Target' hT0 hT1).1
    simp only [v3rpc.rangeCheck, txn.rangeOpOf, hkne, if_false, hs, ht, v3rpc.sortOrderKnown,
      v3rpc.sortTargetKnown]
    simp [show (0 ≤ sint.Z (sortOrdM op.Opt') ∧ sint.Z (sortOrdM op.Opt') ≤ 2) by omega,
      show (0 ≤ sint.Z op.Opt'.Target' ∧ sint.Z op.Opt'.Target' ≤ 4) by omega]
  · exfalso
    have : sint.Z op.Kind' = 0 ∨ sint.Z op.Kind' = 1 ∨ sint.Z op.Kind' = 2 ∨ sint.Z op.Kind' = 3 := by
      omega
    rcases this with h | h | h | h
    · exact k0 (by word)
    · exact k1 (by word)
    · exact k2 (by word)
    · exact h3 (by word)

/-- Every comparison of an input, its nodes' included. -/
def allCmpsL (x : InM) : List Cmp := x.cmps ++ x.subs.flatMap NodeM.cmps

theorem nodeTx_cmps_sub (x : InM) (fr s : Int) :
    ∀ c ∈ (nodeTxL x fr s).cmps, c ∈ allCmpsL x := by
  intro c hc
  unfold nodeTxL at hc
  split at hc
  · simp only at hc
    by_cases hlt : s.toNat < x.subs.length
    · have hn : x.subs.getD s.toNat ⟨[], [], []⟩ ∈ x.subs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      unfold allCmpsL
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hn, hc⟩)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none] at hc
      simp at hc
  · simp at hc

/-- What the check needs of a generated input: its operations drawn (`opOkG`), its comparisons'
keys not empty. -/
structure ChkOk (x : InM) : Prop where
  ops : ∀ op ∈ allOpsL x, opOkG op
  cmps : ∀ c ∈ allCmpsL x, c.Key' ≠ []

/-- A generated transaction has what the check needs. -/
theorem chkOk_of_gen (x : InM) (h : GenShape x) (hk : x.kind = W64 3) : ChkOk x := by
  obtain ⟨-, -, -, -, -, -, h3⟩ := h
  obtain ⟨-, -, -, -, hc, ho, -, -⟩ := h3 hk
  exact ⟨fun op hop => ho op hop, fun c hcm => wks_ne _ (hc c hcm).2.2.2.2.1⟩

theorem any_false_of {α : Type} (l : List α) (f : α → Bool) (h : l.any f = false) :
    ∀ a ∈ l, f a = false := by
  intro a ha
  cases hf : f a
  · rfl
  · have : l.any f = true := List.any_eq_true.2 ⟨a, ha, hf⟩
    rw [h] at this; cases this

/-- **`checkTxnRequest` passes on a transaction the model does not refuse for too many
operations** (at a budget `b`, a nested one at what its parent leaves), and on its branches. -/
theorem check_reqL (x : InM) (hx : ChkOk x) :
    ∀ (n : Nat) (t : TxM), txMeasure x t = n → (∀ c ∈ t.cmps, c ∈ allCmpsL x) →
      (∀ op ∈ t.thn ++ t.els, op ∈ allOpsL x) → ∀ b : w64, 0 ≤ sint.Z b →
      tooManyOpsL x t b = false →
      v3rpc.opCheck (sint.Z b) (.txn (t.cmps.map cmpM) (reqL x t.idx t.thn) (reqL x t.idx t.els)) =
        none := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro t hn hcs hops b hb htm
  rw [tooManyOpsL_unfold] at htm
  split at htm
  · cases htm
  rename_i hle
  have hall := any_false_of _ _ htm
  -- the widths agree
  have hlt := wOpsL_length x hx.ops t.idx t.thn (fun o h => hops o (List.mem_append_left _ h))
  have hle' := wOpsL_length x hx.ops t.idx t.els (fun o h => hops o (List.mem_append_right _ h))
  have hw : v3rpc.txnWidth (t.cmps.map cmpM) (reqL x t.idx t.thn) (reqL x t.idx t.els) =
      max (max t.cmps.length t.thn.length) t.els.length := by
    simp only [v3rpc.txnWidth, reqL, List.length_map, hlt, hle']
    omega
  -- the budget the branches get
  have hb' : sint.Z (b - W64 (max (max t.cmps.length t.thn.length) t.els.length : Nat)) =
      sint.Z b - (max (max t.cmps.length t.thn.length) t.els.length : Nat) := by
    word
  -- each branch passes
  have hbr : ∀ ops : List TOp, (∀ o ∈ ops, o ∈ t.thn ++ t.els) →
      v3rpc.opsCheck (sint.Z b - (max (max t.cmps.length t.thn.length) t.els.length : Nat))
        (reqL x t.idx ops) = none := by
    intro ops
    induction ops with
    | nil => intro _; simp [reqL, wOpsL_nil, v3rpc.opsCheck]
    | cons op ops ih =>
      intro hsub
      have hops' : ∀ o ∈ op :: ops, o ∈ allOpsL x := fun o h => hops o (hsub o h)
      unfold reqL
      rw [wOpsL_cons x hx.ops t.idx op ops hops', List.map_cons]
      simp only [v3rpc.opsCheck]
      have hrest : v3rpc.opsCheck (sint.Z b - (max (max t.cmps.length t.thn.length) t.els.length : Nat))
          ((wOpsL x t.idx ops).map txnReqOp) = none :=
        ih (fun o h => hsub o (List.mem_cons_of_mem _ h))
      have hg := hx.ops op (hops' op List.mem_cons_self)
      by_cases k3 : op.Kind' = W64 3
      · -- a nested transaction
        have hone : v3rpc.opCheck (sint.Z b - (max (max t.cmps.length t.thn.length) t.els.length : Nat))
            (txnReqOp (wOne x t.idx op)) = none := by
          have hn1 : op.Kind' ≠ W64 1 := by rw [k3]; decide
          have hn2 : op.Kind' ≠ W64 2 := by rw [k3]; decide
          have hn0 : op.Kind' ≠ W64 0 := by rw [k3]; decide
          unfold wOne
          rw [if_neg hn1, if_neg hn2, if_neg hn0]
          simp only [txnReqOp]
          have hsubt := hall op (hsub op List.mem_cons_self)
          rw [k3] at hsubt
          simp only [decide_true, Bool.true_and] at hsubt
          have hne : t.thn ≠ [] ∨ t.els ≠ [] := ne_of_mem_app (hsub op List.mem_cons_self)
          have hm := txMeasure_lt x t (sint.Z op.Sub') hne
          rw [hn] at hm
          have hr := IH _ hm (nodeTxL x t.idx (sint.Z op.Sub')) rfl
            (nodeTx_cmps_sub x t.idx (sint.Z op.Sub')) (nodeTx_ops_sub x t.idx (sint.Z op.Sub'))
            _ (by rw [hb']; omega) hsubt
          rw [hb'] at hr
          simpa [reqL, txnReqOps_eq] using hr
        rw [hone]
        exact hrest
      · rw [opCheck_wOne_leaf x t.idx op hg _ k3]
        exact hrest
  rw [opCheck_txn_eq, hw, if_neg (by omega)]
  have hck : (t.cmps.map cmpM).any (fun c => decide (c.key = [])) = false := by
    rw [List.any_eq_false]
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    rw [cmpM_key]
    simpa using hx.cmps c' (hcs c' hc')
  rw [if_neg (by rw [hck]; decide)]
  rw [hbr t.thn (fun o h => List.mem_append_left _ h)]
  exact hbr t.els (fun o h => List.mem_append_right _ h)

/-- **The handler's first check passes on a generated input's transaction.** -/
theorem txnCheck_genIn (x : InM) (hx : ChkOk x) (htm : tooManyOpsL x (topTxL x) (W64 128) = false) :
    v3rpc.txnCheck etcdMaxTxnOps (x.cmps.map cmpM) (reqL x (-1) x.thn) (reqL x (-1) x.els) = none := by
  have h := check_reqL x hx _ (topTxL x) rfl (fun c hc => List.mem_append_left _ hc)
    (fun o ho => by unfold allOpsL; exact List.mem_append_left _ (by simpa [topTxL] using ho))
    (W64 128) (by decide) htm
  rw [sint_etcdMaxTxnOps rfl] at h
  unfold v3rpc.txnCheck
  simpa [topTxL] using h

/-- **The handler refuses a generated input's transaction only for a key written twice**
(`checkIntervals` of a branch). -/
theorem txnRefusal_genIn (x : InM) (hx : ChkOk x) (htm : tooManyOpsL x (topTxL x) (W64 128) = false) :
    txnRefusal (txnWireOf (txnOfIn x)) =
      match v3rpc.ivCheck (reqL x (-1) x.thn), v3rpc.ivCheck (reqL x (-1) x.els) with
      | some _, some _ => none
      | _, _ => some .duplicateKey := by
  rw [txnWireOf_txnOfIn]
  unfold txnRefusal v3rpc.txnAllCheck
  have h := txnCheck_genIn x hx htm
  unfold reqL at h
  simp only [h]
  rfl

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
