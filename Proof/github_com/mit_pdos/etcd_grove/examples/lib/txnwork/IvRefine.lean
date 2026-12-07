/-
Lean-first (no Rocq counterpart).

# txnwork: the handler's `checkIntervals` is the model's `branchOk` (kvscw, #84, 2026-12-06)

On a branch of a generated input's transaction, etcd's `checkIntervals` (the fork's, with the reverse
loop) passes exactly when the model's `branchOk` does (`iv_branch`), both directions, at every depth:
both are the pairwise rule on the branch's write items (`IvSeq.lean`'s `ivFinish_iff`; the model's
`pairsBad`, `pairsBad_false_iff`), the server's in the order deletes, nested transactions, puts, the
model's in the operations' order (a permutation, `perm_items`), the items the same on non-empty keys
(`norm`). So the handler refuses a generated input's transaction with `ErrDuplicateKey` exactly when
the model refuses it with `Fail 2` (`txnRefusal_iff`). Heap-free; a defs module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnWire
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.IvSeq
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.BranchLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork client
open go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver v3rpc

section pure
variable [GooseExts]

/-! ## The model's items -/

/-- The keys a `wset` deletes (its ranges). -/
def delCovL (w : WSetM) (k : GoString) : Bool :=
  (w.delKeys.zip w.delEnds).any (fun p => inRangeL k p.1 p.2)

/-- A `wset` as an item. -/
def wIt (w : WSetM) : It := (fun k => decide (k ∈ w.puts), delCovL w)

/-- An item on non-empty keys only. -/
def norm (a : It) : It := (fun k => decide (k ≠ []) && a.1 k, fun k => decide (k ≠ []) && a.2 k)

theorem compat_norm (a b : It) : compat (norm a) (norm b) ↔ compat a b := by
  unfold compat norm
  constructor <;> intro h k hk <;> have := h k hk <;> simpa [hk] using this

theorem pairwise_norm (l : List It) : (l.map norm).Pairwise compat ↔ l.Pairwise compat := by
  rw [List.pairwise_map]
  constructor <;> intro h
  · exact h.imp (fun hab => (compat_norm _ _).1 hab)
  · exact h.imp (fun hab => (compat_norm _ _).2 hab)

theorem any_norm1 (l : List It) (k : GoString) (hk : k ≠ []) :
    (l.map norm).any (fun a => a.1 k) = l.any (fun a => a.1 k) := by
  rw [List.any_map]; simp [norm, hk, Function.comp_def]

theorem any_norm2 (l : List It) (k : GoString) (hk : k ≠ []) :
    (l.map norm).any (fun a => a.2 k) = l.any (fun a => a.2 k) := by
  rw [List.any_map]; simp [norm, hk, Function.comp_def]

theorem coversL_eq (w : WSetM) (k : GoString) : coversL w k = (decide (k ∈ w.puts) || delCovL w k) := rfl

/-- **The model's pair check is the pairwise rule** (its items' puts not empty). -/
theorem pairsBad_false_iff (items : List WSetM) (hne : ∀ w ∈ items, ∀ k ∈ w.puts, k ≠ []) :
    pairsBad items = false ↔ (items.map wIt).Pairwise compat := by
  rw [List.pairwise_iff_getElem]
  have hb : pairsBad items = false ↔ ∀ i j (hi : i < items.length) (hj : j < items.length), i ≠ j →
      ∀ p ∈ items[i].puts, coversL items[j] p = false := by
    unfold pairsBad
    rw [Bool.eq_false_iff]
    simp only [ne_eq, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      not_exists, not_and]
    constructor
    · intro h i j hi hj hij p hp
      have := h i hi j hj hij p
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
      cases hc : coversL items[j] p
      · rfl
      · exact absurd hc (this hp)
    · intro h i hi j hj hij p hp hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hc
      rw [h i j hi hj hij p hp] at hc; cases hc
  rw [hb]
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro h i j hi hj hij k hk
    simp only [wIt]
    constructor
    · intro hp
      have := h i j hi hj (by omega) k (of_decide_eq_true hp)
      rw [coversL_eq, Bool.or_eq_false_iff] at this
      exact this
    · intro hp
      have := h j i hj hi (by omega) k (of_decide_eq_true hp)
      rw [coversL_eq, Bool.or_eq_false_iff] at this
      exact this
  · intro h i j hi hj hij p hp
    have hp0 := hne _ (List.getElem_mem hi) p hp
    rw [coversL_eq, Bool.or_eq_false_iff]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact (h i j hi hj hlt p hp0).1 (decide_eq_true hp)
    · exact (h j i hj hi hlt p hp0).2 (decide_eq_true hp)

/-! ## `union` -/

theorem foldl_addNew_mem : ∀ (l acc : List GoString) (k : GoString),
    k ∈ l.foldl addNew acc ↔ k ∈ acc ∨ k ∈ l
  | [], acc, k => by simp
  | a :: l, acc, k => by
    rw [List.foldl_cons, foldl_addNew_mem l, addNew]
    by_cases ha : a ∈ acc
    · rw [if_pos ha]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl ha
          · exact Or.inr h
    · rw [if_neg ha]; simp [or_assoc]

theorem unionL_puts (a b : WSetM) (k : GoString) : k ∈ (unionL a b).puts ↔ k ∈ a.puts ∨ k ∈ b.puts := by
  unfold unionL; exact foldl_addNew_mem _ _ _

theorem delCovL_union (a b : WSetM) (ha : WsOk a) (k : GoString) :
    delCovL (unionL a b) k = (delCovL a k || delCovL b k) := by
  unfold delCovL unionL
  simp only
  rw [List.zip_append ha, List.any_append]

theorem foldl_union_res : ∀ (items : List WSetM) (w0 : WSetM), WsOk w0 → (∀ w ∈ items, WsOk w) →
    (∀ k, k ∈ (items.foldl unionL w0).puts ↔ k ∈ w0.puts ∨ items.any (fun w => decide (k ∈ w.puts))) ∧
      ∀ k, delCovL (items.foldl unionL w0) k = (delCovL w0 k || items.any (fun w => delCovL w k))
  | [], w0, _, _ => by simp
  | w :: items, w0, h0, hs => by
    obtain ⟨ih1, ih2⟩ := foldl_union_res items (unionL w0 w) (wsOk_union _ _ h0 (hs w List.mem_cons_self))
      (fun w' h => hs w' (List.mem_cons_of_mem _ h))
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [List.foldl_cons, ih1 k, unionL_puts]
      simp [or_assoc]
    · rw [List.foldl_cons, ih2 k, delCovL_union _ _ h0, List.any_cons, Bool.or_assoc]

/-! ## The model's loop -/

/-- An operation's item in the model's loop (a range has none). -/
def mItem (x : InM) (fr : Int) (op : TOp) : Option WSetM :=
  if op.Kind' = W64 1 then some ⟨[op.Key'], [], []⟩
  else if op.Kind' = W64 2 then some ⟨[], [op.Key'], [op.End']⟩
  else if op.Kind' = W64 3 then
    some (unionL (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).1
      (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).1)
  else none

/-- A nested transaction's branches pass the model's check. -/
def subOk (x : InM) (fr : Int) (op : TOp) : Prop :=
  op.Kind' = W64 3 →
    (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).2 = true ∧
    (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).2 = true

theorem boFold_some (x : InM) (fr : Int) : ∀ (ops : List TOp) (acc : List WSetM),
    (∀ op ∈ ops, subOk x fr op) →
    ops.foldl (boStepL x fr) (some acc) = some (acc ++ ops.filterMap (mItem x fr))
  | [], acc, _ => by simp
  | op :: ops, acc, h => by
    have h0 := h op List.mem_cons_self
    have hs : ∀ o ∈ ops, subOk x fr o := fun o ho => h o (List.mem_cons_of_mem _ ho)
    rw [List.foldl_cons, List.filterMap_cons]
    simp only [boStepL, Option.bind, mItem]
    by_cases k1 : op.Kind' = W64 1
    · simp only [k1, ↓reduceIte]; rw [boFold_some x fr ops _ hs]; simp
    by_cases k2 : op.Kind' = W64 2
    · simp only [k2, ↓reduceIte, show W64 2 ≠ W64 1 by decide]; rw [boFold_some x fr ops _ hs]; simp
    by_cases k3 : op.Kind' = W64 3
    · obtain ⟨a, b⟩ := h0 k3
      simp only [k3, ↓reduceIte, show W64 3 ≠ W64 1 by decide, show W64 3 ≠ W64 2 by decide, a, b,
        Bool.and_self]
      rw [boFold_some x fr ops _ hs]; simp
    · simp only [k1, k2, k3, ↓reduceIte]; rw [boFold_some x fr ops _ hs]

theorem boFold_none (x : InM) (fr : Int) : ∀ (ops : List TOp) (acc : List WSetM),
    (∃ op ∈ ops, ¬ subOk x fr op) → ops.foldl (boStepL x fr) (some acc) = none
  | [], acc, ⟨_, h, _⟩ => by cases h
  | op :: ops, acc, ⟨o, ho, hn⟩ => by
    rw [List.foldl_cons]
    by_cases hs : subOk x fr op
    · have : ∃ o ∈ ops, ¬ subOk x fr o := by
        rcases List.mem_cons.1 ho with rfl | ho
        · exact absurd hs hn
        · exact ⟨o, ho, hn⟩
      unfold boStepL
      simp only [Option.bind]
      by_cases k1 : op.Kind' = W64 1
      · simp only [k1, ↓reduceIte]; exact boFold_none x fr ops _ this
      by_cases k2 : op.Kind' = W64 2
      · simp only [k2, ↓reduceIte, show W64 2 ≠ W64 1 by decide]; exact boFold_none x fr ops _ this
      by_cases k3 : op.Kind' = W64 3
      · obtain ⟨a, b⟩ := hs k3
        simp only [k3, ↓reduceIte, show W64 3 ≠ W64 1 by decide, show W64 3 ≠ W64 2 by decide, a, b,
          Bool.and_self]
        exact boFold_none x fr ops _ this
      · simp only [k1, k2, k3, ↓reduceIte]; exact boFold_none x fr ops _ this
    · unfold subOk at hs
      have k3 : op.Kind' = W64 3 := Classical.byContradiction fun h => hs (fun h' => absurd h' h)
      have hb : ¬ ((branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).2 &&
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).2) = true := by
        intro h; rw [Bool.and_eq_true] at h; exact hs (fun _ => h)
      unfold boStepL
      simp only [Option.bind, k3, ↓reduceIte, show W64 3 ≠ W64 1 by decide, show W64 3 ≠ W64 2 by decide,
        hb]
      exact foldl_boStepL_none x fr ops

/-! ## The server's lists for a branch -/

theorem putOfOp_key (o : OpFull) : (putOfOp (txn.putTxnOp o)).key = o.key := by
  unfold txn.putTxnOp
  by_cases h1 : o.ignoreValue = true <;> by_cases h2 : o.ignoreLease = true <;>
    simp [h1, h2, putOfOp, txn.putOpOf]

/-- What the induction needs of a branch's operations. -/
def OpsIn (x : InM) (ops : List TOp) : Prop := ∀ op ∈ ops, op ∈ allOpsL x

theorem opsIn_tail {x : InM} {op : TOp} {ops : List TOp} (h : OpsIn x (op :: ops)) : OpsIn x ops :=
  fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem reqL_cons (x : InM) (hx : ChkOk x) (fr : Int) (op : TOp) (ops : List TOp)
    (h : OpsIn x (op :: ops)) : reqL x fr (op :: ops) = txnReqOp (wOne x fr op) :: reqL x fr ops := by
  unfold reqL; rw [wOpsL_cons x hx.ops fr op ops h, List.map_cons]

theorem reqL_nil (x : InM) (fr : Int) : reqL x fr [] = [] := by simp [reqL, wOpsL_nil]

/-- The kinds a generated operation has. -/
theorem kind4 (op : TOp) (h : opOkG op) :
    op.Kind' = W64 0 ∨ op.Kind' = W64 1 ∨ op.Kind' = W64 2 ∨ op.Kind' = W64 3 := by
  obtain ⟨h0, h1, -⟩ := h
  have : sint.Z op.Kind' = 0 ∨ sint.Z op.Kind' = 1 ∨ sint.Z op.Kind' = 2 ∨ sint.Z op.Kind' = 3 := by omega
  rcases this with h | h | h | h
  · left; word
  · right; left; word
  · right; right; left; word
  · right; right; right; word

theorem wOne_put (x : InM) (fr : Int) (op : TOp) (k1 : op.Kind' = W64 1) :
    ∃ o, txnReqOp (wOne x fr op) = .put o ∧ o.key = op.Key' := by
  unfold wOne; rw [if_pos k1, txnReqOp_putTxnOp]
  refine ⟨_, rfl, ?_⟩
  rw [putOfOp_key, putWireOf_putOpts]; simp [txn.putOpOf]

theorem wOne_del (x : InM) (fr : Int) (op : TOp) (k2 : op.Kind' = W64 2) :
    txnReqOp (wOne x fr op) = .delete (delW op.Key' op.End') := by
  unfold wOne; rw [if_neg (by rw [k2]; decide), if_pos k2]; rfl

theorem wOne_range (x : InM) (fr : Int) (op : TOp) (k0 : op.Kind' = W64 0) :
    txnReqOp (wOne x fr op) = .range (rangeW op.Key' op.End' op.Opt') := by
  unfold wOne; rw [if_neg (by rw [k0]; decide), if_neg (by rw [k0]; decide), if_pos k0]; rfl

theorem wOne_txn (x : InM) (fr : Int) (op : TOp) (k3 : op.Kind' = W64 3) :
    txnReqOp (wOne x fr op) = .txn ((nodeTxL x fr (sint.Z op.Sub')).cmps.map cmpM)
      (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn)
      (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els) := by
  unfold wOne
  rw [if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide), if_neg (by rw [k3]; decide)]
  simp only [txnReqOp, reqL, txnReqOps_eq]

theorem levelDels_reqL (x : InM) (hx : ChkOk x) (fr : Int) : ∀ ops : List TOp, OpsIn x ops →
    levelDels (reqL x fr ops) =
      (ops.filter (fun op => decide (op.Kind' = W64 2))).map (fun op => delIvl (delW op.Key' op.End'))
  | [], _ => by simp [reqL_nil, levelDels]
  | op :: ops, h => by
    rw [reqL_cons x hx fr op ops h]
    have ih := levelDels_reqL x hx fr ops (opsIn_tail h)
    rcases kind4 op (hx.ops op (h op List.mem_cons_self)) with k | k | k | k
    · rw [wOne_range x fr op k]; simp [levelDels, ih, k]
    · obtain ⟨o, ho, -⟩ := wOne_put x fr op k; rw [ho]; simp [levelDels, ih, k]
    · rw [wOne_del x fr op k]; simp [levelDels, ih, k]
    · rw [wOne_txn x fr op k]; simp [levelDels, ih, k]

theorem levelPuts_reqL (x : InM) (hx : ChkOk x) (fr : Int) : ∀ ops : List TOp, OpsIn x ops →
    levelPuts (reqL x fr ops) = (ops.filter (fun op => decide (op.Kind' = W64 1))).map TOp.Key'
  | [], _ => by simp [reqL_nil, levelPuts]
  | op :: ops, h => by
    rw [reqL_cons x hx fr op ops h]
    have ih := levelPuts_reqL x hx fr ops (opsIn_tail h)
    rcases kind4 op (hx.ops op (h op List.mem_cons_self)) with k | k | k | k
    · rw [wOne_range x fr op k]; simp [levelPuts, ih, k]
    · obtain ⟨o, ho, hk⟩ := wOne_put x fr op k; rw [ho]; simp [levelPuts, ih, k, hk]
    · rw [wOne_del x fr op k]; simp [levelPuts, ih, k]
    · rw [wOne_txn x fr op k]; simp [levelPuts, ih, k]

/-! ## The induction -/

/-- A branch's model writes and the server's result agree. -/
def RelW (w : WSetM) (P : List GoString) (D : List adt.IvlS) : Prop :=
  (∀ k, k ∈ P ↔ k ∈ w.puts) ∧ (∀ k, k ≠ [] → hits D k = delCovL w k) ∧ (∀ k ∈ P, k ≠ []) ∧
    (∀ d ∈ D, ∃ o : OpFull, o.key ≠ [] ∧ d = delIvl o)

/-- What the induction proves of a branch. -/
def IvOk (x : InM) (fr : Int) (ops : List TOp) : Prop :=
  (ivCheck (reqL x fr ops)).isSome = (branchOkL x fr ops).2 ∧
    ∀ P D, ivCheck (reqL x fr ops) = some (P, D) → RelW (branchOkL x fr ops).1 P D

theorem selOk_of (ds : List adt.IvlS) (h : ∀ d ∈ ds, ∃ o : OpFull, o.key ≠ [] ∧ d = delIvl o) :
    SelOk ds := by
  unfold SelOk unionSel
  rw [List.filter_eq_self]
  intro d hd
  obtain ⟨o, ho, rfl⟩ := h d hd
  have := unionSel_mem o [delIvl o] ho List.mem_cons_self
  unfold unionSel at this
  exact (List.mem_filter.1 this).2

/-- A delete's item: its interval's hits are its range (keys not empty). -/
theorem hits_delW (key e k : GoString) (hkey : key ≠ []) (hk : k ≠ []) :
    hits [delIvl (delW key e)] k = inRangeL k key e := by
  obtain ⟨h1, h2⟩ := deleteWireOf_delOpts key e hkey
  rw [inRangeL_eq]
  cases h : inRange key e k
  · cases hh : hits [delIvl (delW key e)] k
    · rfl
    · have := inRange_of_hits _ _ hh; rw [h1, h2, h] at this; cases this
  · have := hits_of_inRange (delW key e) k hk (by rw [h1]; exact hkey) (by rw [h1, h2]; exact h)
    exact this


/-! ## The items, both sides -/

/-- An operation's item (the model's, on non-empty keys; none for a range). -/
def cI (x : InM) (fr : Int) (op : TOp) : It :=
  match mItem x fr op with
  | some w => norm (wIt w)
  | none => (fun _ => false, fun _ => false)

theorem dk12 : decide ((W64 1 : w64) = W64 2) = false := by decide
theorem dk13 : decide ((W64 1 : w64) = W64 3) = false := by decide
theorem dk11 : decide ((W64 1 : w64) = W64 1) = true := by decide
theorem dk21 : decide ((W64 2 : w64) = W64 1) = false := by decide
theorem dk23 : decide ((W64 2 : w64) = W64 3) = false := by decide
theorem dk22 : decide ((W64 2 : w64) = W64 2) = true := by decide
theorem dk31 : decide ((W64 3 : w64) = W64 1) = false := by decide
theorem dk32 : decide ((W64 3 : w64) = W64 2) = false := by decide
theorem dk33 : decide ((W64 3 : w64) = W64 3) = true := by decide
theorem dk01 : decide ((W64 0 : w64) = W64 1) = false := by decide
theorem dk02 : decide ((W64 0 : w64) = W64 2) = false := by decide
theorem dk03 : decide ((W64 0 : w64) = W64 3) = false := by decide

/-- **The model's items are the server's, permuted**: deletes, nested transactions, puts. -/
theorem perm_items (x : InM) (fr : Int) : ∀ ops : List TOp, (∀ op ∈ ops, opOkG op) →
    ((ops.filterMap (mItem x fr)).map (norm ∘ wIt)).Perm
      ((ops.filter (fun op => decide (op.Kind' = W64 2))).map (cI x fr) ++
        (ops.filter (fun op => decide (op.Kind' = W64 3))).map (cI x fr) ++
        (ops.filter (fun op => decide (op.Kind' = W64 1))).map (cI x fr))
  | [], _ => by simp
  | op :: ops, h => by
    have ih := perm_items x fr ops (fun o ho => h o (List.mem_cons_of_mem _ ho))
    rcases kind4 op (h op List.mem_cons_self) with k | k | k | k
    · have hm : mItem x fr op = none := by simp [mItem, k]
      simp only [List.filterMap_cons, hm, List.filter_cons, k, dk01, dk02, dk03, Bool.false_eq_true,
        ↓reduceIte]
      exact ih
    · obtain ⟨w, hm⟩ : ∃ w, mItem x fr op = some w := ⟨⟨[op.Key'], [], []⟩, by simp [mItem, k]⟩
      simp only [List.filterMap_cons, hm, List.filter_cons, k, decide_true, dk11, dk12, dk13, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, Function.comp_apply]
      have hc : cI x fr op = norm (wIt w) := by simp [cI, hm]
      rw [hc]
      exact (ih.cons _).trans List.perm_middle.symm
    · obtain ⟨w, hm⟩ : ∃ w, mItem x fr op = some w := ⟨⟨[], [op.Key'], [op.End']⟩, by simp [mItem, k]⟩
      simp only [List.filterMap_cons, hm, List.filter_cons, k, decide_true, dk21, dk22, dk23, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, Function.comp_apply, List.cons_append]
      have hc : cI x fr op = norm (wIt w) := by simp [cI, hm]
      rw [hc]
      exact ih.cons _
    · obtain ⟨w, hm⟩ : ∃ w, mItem x fr op = some w := ⟨unionL
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).1
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).1,
          by simp [mItem, k]⟩
      simp only [List.filterMap_cons, hm, List.filter_cons, k, decide_true, dk31, dk32, dk33, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, Function.comp_apply]
      have hc : cI x fr op = norm (wIt w) := by simp [cI, hm]
      rw [hc, List.append_assoc, List.cons_append]
      rw [List.append_assoc] at ih
      exact (ih.cons _).trans List.perm_middle.symm

theorem perm_any {l₁ l₂ : List It} (h : l₁.Perm l₂) (f : It → Bool) : l₁.any f = l₂.any f := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨a, ha, hf⟩ => ⟨a, h.mem_iff.1 ha, hf⟩, fun ⟨a, ha, hf⟩ => ⟨a, h.mem_iff.2 ha, hf⟩⟩

theorem norm_eq (a b : It) (h1 : ∀ k, k ≠ [] → a.1 k = b.1 k) (h2 : ∀ k, k ≠ [] → a.2 k = b.2 k) :
    norm a = norm b := by
  unfold norm
  ext k
  · by_cases hk : k = []
    · simp [hk]
    · simp [hk, h1 k hk]
  · by_cases hk : k = []
    · simp [hk]
    · simp [hk, h2 k hk]

/-- The nested transactions' check results, against the model's items. -/
theorem ivNest_reqL (x : InM) (hx : ChkOk x) (fr : Int) : ∀ ops : List TOp, OpsIn x ops →
    (∀ op ∈ ops, op.Kind' = W64 3 →
      IvOk x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn ∧
      IvOk x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els) →
    ((ivNest (reqL x fr ops)).isSome ↔ ∀ op ∈ ops, subOk x fr op) ∧
    ∀ nest, ivNest (reqL x fr ops) = some nest →
      (nest.map nIt).map norm = (ops.filter (fun op => decide (op.Kind' = W64 3))).map (cI x fr) ∧
      ∀ r ∈ nest, NestOk r ∧ ∀ d ∈ r.delsThen ++ r.delsElse, ∃ o : OpFull, o.key ≠ [] ∧ d = delIvl o
  | [], _, _ => by
    simp only [reqL_nil, ivNest, Option.isSome_some, List.not_mem_nil, false_imp_iff, imp_true_iff,
      true_iff, Option.some.injEq]
    refine ⟨trivial, fun nest h => ?_⟩
    subst h; simp
  | op :: ops, h, hs => by
    have ih := ivNest_reqL x hx fr ops (opsIn_tail h) (fun o ho => hs o (List.mem_cons_of_mem _ ho))
    rw [reqL_cons x hx fr op ops h]
    have hsubT : ∀ k : w64, op.Kind' = k → k ≠ W64 3 → subOk x fr op := by
      intro k hk h3 h'; rw [hk] at h'; exact absurd h' h3
    rcases kind4 op (hx.ops op (h op List.mem_cons_self)) with k | k | k | k
    · rw [wOne_range x fr op k]
      simp only [ivNest, List.mem_cons, forall_eq_or_imp, hsubT _ k (by decide), true_and,
        List.filter_cons, k, dk03, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · obtain ⟨o, ho, -⟩ := wOne_put x fr op k
      rw [ho]
      simp only [ivNest, List.mem_cons, forall_eq_or_imp, hsubT _ k (by decide), true_and,
        List.filter_cons, k, dk13, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · rw [wOne_del x fr op k]
      simp only [ivNest, List.mem_cons, forall_eq_or_imp, hsubT _ k (by decide), true_and,
        List.filter_cons, k, dk23, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · rw [wOne_txn x fr op k]
      obtain ⟨⟨hT1, hT2⟩, ⟨hE1, hE2⟩⟩ := hs op List.mem_cons_self k
      simp only [List.filter_cons, k, dk33, decide_true, ↓reduceIte, List.map_cons, List.mem_cons,
        forall_eq_or_imp]
      have hsk : subOk x fr op ↔
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).2 = true ∧
          (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).2 = true :=
        ⟨fun h' => h' k, fun h' _ => h'⟩
      rw [hsk, ← hT1, ← hE1]
      unfold ivNest
      have eT : (ivNest (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn)).bind
          (ivFinish (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn)) =
          ivCheck (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn) := rfl
      have eE : (ivNest (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els)).bind
          (ivFinish (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els)) =
          ivCheck (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els) := rfl
      rw [eT, eE]
      cases cT : ivCheck (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn) with
      | none => simp
      | some rT =>
        cases cE : ivCheck (reqL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els) with
        | none => simp
        | some rE =>
          obtain ⟨pT, dT⟩ := rT
          obtain ⟨pE, dE⟩ := rE
          have RT := hT2 pT dT cT
          have RE := hE2 pE dE cE
          cases cR : ivNest (reqL x fr ops) with
          | none =>
            simp only [Option.isSome_some, true_and, Option.isSome_none, Bool.false_eq_true, false_iff,
              reduceCtorEq, false_imp_iff, imp_true_iff, and_true]
            rw [cR] at ih
            exact fun h' => absurd (ih.1.2 h') (by simp)
          | some rs =>
            rw [cR] at ih
            obtain ⟨ih1, ih2⟩ := ih
            simp only [Option.isSome_some, true_and, true_iff, Option.some.injEq]
            refine ⟨ih1.1 rfl, fun nest hnest => ?_⟩
            subst hnest
            obtain ⟨hm, hok⟩ := ih2 rs rfl
            have hmI : mItem x fr op = some (unionL
                (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn).1
                (branchOkL x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els).1) := by
              simp [mItem, k]
            refine ⟨?_, ?_⟩
            · simp only [List.map_cons, hm, List.cons.injEq, and_true]
              simp only [cI, hmI]
              apply norm_eq
              · intro k hk
                simp only [nIt, wIt, List.mem_append, decide_eq_decide, unionL_puts]
                rw [RT.1 k, RE.1 k]
              · intro k hk
                simp only [nIt, wIt]
                rw [hits_append, RT.2.1 k hk, RE.2.1 k hk, delCovL_union _ _ (branchOkL_ok _ _ _)]
            · intro r hr
              rcases List.mem_cons.1 hr with rfl | hr
              · refine ⟨⟨selOk_of _ RT.2.2.2, selOk_of _ RE.2.2.2, ?_⟩, ?_⟩
                · intro k hk
                  rcases List.mem_append.1 hk with hk | hk
                  · exact RT.2.2.1 k hk
                  · exact RE.2.2.1 k hk
                · intro d hd
                  rcases List.mem_append.1 hd with hd | hd
                  · exact RT.2.2.2 d hd
                  · exact RE.2.2.2 d hd
              · exact hok r hr

/-- The server's items of a branch, on non-empty keys, are the operations' (`cI`). -/
theorem srv_norm (x : InM) (hx : ChkOk x) (fr : Int) (ops : List TOp) (hops : OpsIn x ops)
    (nest : List NestRes)
    (hmap : (nest.map nIt).map norm = (ops.filter (fun op => decide (op.Kind' = W64 3))).map (cI x fr)) :
    ((levelDels (reqL x fr ops)).map dIt ++ nest.map nIt ++ (levelPuts (reqL x fr ops)).map pIt).map norm =
      (ops.filter (fun op => decide (op.Kind' = W64 2))).map (cI x fr) ++
        (ops.filter (fun op => decide (op.Kind' = W64 3))).map (cI x fr) ++
        (ops.filter (fun op => decide (op.Kind' = W64 1))).map (cI x fr) := by
  rw [levelDels_reqL x hx fr ops hops, levelPuts_reqL x hx fr ops hops, List.map_append,
    List.map_append, hmap]
  have hA : (((ops.filter (fun op => decide (op.Kind' = W64 2))).map
      (fun op => delIvl (delW op.Key' op.End'))).map dIt).map norm =
      (ops.filter (fun op => decide (op.Kind' = W64 2))).map (cI x fr) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro op hop
    obtain ⟨hmem, hk⟩ := List.mem_filter.1 hop
    have k2 : op.Kind' = W64 2 := of_decide_eq_true hk
    have hkey : op.Key' ≠ [] := wks_ne _ ((hx.ops op (hops op hmem)).2.2.2.2 k2).1
    simp only [Function.comp_apply, cI, mItem, k2, show W64 2 ≠ W64 1 by decide, ↓reduceIte]
    apply norm_eq
    · intro k hk; simp [dIt, wIt]
    · intro k hk; simp only [dIt, wIt, delCovL]; rw [hits_delW _ _ _ hkey hk]; simp
  have hC : (((ops.filter (fun op => decide (op.Kind' = W64 1))).map TOp.Key').map pIt).map norm =
      (ops.filter (fun op => decide (op.Kind' = W64 1))).map (cI x fr) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro op hop
    have k1 : op.Kind' = W64 1 := of_decide_eq_true (List.mem_filter.1 hop).2
    simp only [Function.comp_apply, cI, mItem, k1, ↓reduceIte]
    apply norm_eq
    · intro k hk; simp [pIt, wIt]
    · intro k hk; simp [pIt, wIt, delCovL]
  rw [hA, hC]

theorem any_of_perm_norm {l1 l2 : List It} (h : (l2.map norm).Perm (l1.map norm)) (k : GoString)
    (hk : k ≠ []) :
    l1.any (fun a => a.1 k) = l2.any (fun a => a.1 k) ∧ l1.any (fun a => a.2 k) = l2.any (fun a => a.2 k) := by
  rw [← any_norm1 l1 k hk, ← any_norm1 l2 k hk, ← any_norm2 l1 k hk, ← any_norm2 l2 k hk]
  exact ⟨(perm_any h _).symm, (perm_any h _).symm⟩

theorem any_hits1 (ds : List adt.IvlS) (k : GoString) : ds.any (fun d => hits [d] k) = hits ds k := by
  simp [hits]

/-- **`checkIntervals` is the model's `branchOk`** on every branch of a generated input, at every
depth: the same verdict, and the same writes. -/
theorem iv_branch (x : InM) (hx : ChkOk x) : ∀ (n : Nat) (fr : Int) (ops : List TOp),
    brMeasure x fr ops = n → OpsIn x ops → IvOk x fr ops := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro fr ops hn hops
  have hsub : ∀ op ∈ ops, op.Kind' = W64 3 →
      IvOk x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).thn ∧
      IvOk x (nodeTxL x fr (sint.Z op.Sub')).idx (nodeTxL x fr (sint.Z op.Sub')).els := by
    intro op hop _
    have hne : ops ≠ [] := List.ne_nil_of_mem hop
    have hs := nodeTx_ops_sub x fr (sint.Z op.Sub')
    refine ⟨IH _ ?_ _ _ rfl (fun o h => hs o (List.mem_append_left _ h)),
      IH _ ?_ _ _ rfl (fun o h => hs o (List.mem_append_right _ h))⟩
    · rw [← hn]; exact brMeasure_lt x fr _ ops hne _ (Or.inl rfl)
    · rw [← hn]; exact brMeasure_lt x fr _ ops hne _ (Or.inr rfl)
  obtain ⟨hN1, hN2⟩ := ivNest_reqL x hx fr ops hops hsub
  have hcheck : ivCheck (reqL x fr ops) = (ivNest (reqL x fr ops)).bind (ivFinish (reqL x fr ops)) := rfl
  unfold IvOk
  rw [branchOkL_unfold, hcheck]
  by_cases hall : ∀ op ∈ ops, subOk x fr op
  · rw [boFold_some x fr ops [] hall, List.nil_append]
    obtain ⟨nest, hnest⟩ := Option.isSome_iff_exists.1 (hN1.2 hall)
    obtain ⟨hmap, hnok⟩ := hN2 nest hnest
    rw [hnest, Option.bind_some]
    have hWs : ∀ w ∈ ops.filterMap (mItem x fr), WsOk w := by
      intro w hw
      obtain ⟨op, -, hm⟩ := List.mem_filterMap.1 hw
      unfold mItem at hm
      split at hm
      · cases hm; rfl
      split at hm
      · cases hm; rfl
      split at hm
      · cases hm; exact wsOk_union _ _ (branchOkL_ok _ _ _) (branchOkL_ok _ _ _)
      · cases hm
    have hne : ∀ w ∈ ops.filterMap (mItem x fr), ∀ k ∈ w.puts, k ≠ [] := by
      intro w hw k hk
      obtain ⟨op, hop, hm⟩ := List.mem_filterMap.1 hw
      have hg := hx.ops op (hops op hop)
      unfold mItem at hm
      split at hm
      · rename_i k1
        cases hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        exact wks_ne _ (hg.2.2.2.1 k1).1
      split at hm
      · cases hm; simp at hk
      split at hm
      · rename_i _ _ k3
        cases hm
        obtain ⟨⟨hT1, hT2⟩, ⟨hE1, hE2⟩⟩ := hsub op hop k3
        obtain ⟨a, b⟩ := hall op hop k3
        rcases (unionL_puts _ _ k).1 hk with hk | hk
        · rw [← hT1] at a
          obtain ⟨⟨P, D⟩, hc⟩ := Option.isSome_iff_exists.1 a
          have R := hT2 P D hc
          exact R.2.2.1 k ((R.1 k).2 hk)
        · rw [← hE1] at b
          obtain ⟨⟨P, D⟩, hc⟩ := Option.isSome_iff_exists.1 b
          have R := hE2 P D hc
          exact R.2.2.1 k ((R.1 k).2 hk)
      · cases hm
    have hputs_ne : ∀ k ∈ levelPuts (reqL x fr ops), k ≠ [] := by
      intro k hk
      rw [levelPuts_reqL x hx fr ops hops] at hk
      obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hk
      obtain ⟨hmem, hk1⟩ := List.mem_filter.1 hop
      exact wks_ne _ ((hx.ops op (hops op hmem)).2.2.2.1 (of_decide_eq_true hk1)).1
    have hperm := perm_items x fr ops (fun op h => hx.ops op (hops op h))
    have hsrv := srv_norm x hx fr ops hops nest hmap
    have hpm : (((ops.filterMap (mItem x fr)).map wIt).map norm).Perm
        (((levelDels (reqL x fr ops)).map dIt ++ nest.map nIt ++
          (levelPuts (reqL x fr ops)).map pIt).map norm) := by
      rw [hsrv, List.map_map]; exact hperm
    have hiff : (ivFinish (reqL x fr ops) nest).isSome = true ↔
        pairsBad (ops.filterMap (mItem x fr)) = false := by
      rw [ivFinish_iff _ nest (fun r h => (hnok r h).1) hputs_ne, pairsBad_false_iff _ hne,
        ← pairwise_norm, ← pairwise_norm (List.map wIt _)]
      exact (hpm.pairwise_iff (by intro a b h; exact compat_symm h)).symm
    unfold boFin
    cases hpb : pairsBad (ops.filterMap (mItem x fr))
    · simp only [hpb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hiff.2 hpb, fun P D hPD => ?_⟩
      obtain ⟨r1, r2, r3⟩ := ivFinish_res _ nest (fun r h => (hnok r h).1) P D hPD
      obtain ⟨u1, u2⟩ := foldl_union_res (ops.filterMap (mItem x fr)) zW wsOk_zW hWs
      have hPne : ∀ k ∈ P, k ≠ [] := by
        intro k hk
        rcases (r1 k).1 hk with h | h
        · obtain ⟨r, hr, hk'⟩ := List.any_eq_true.1 h
          exact (hnok r hr).1.2.2 k (by simpa [nIt] using hk')
        · exact hputs_ne k h
      have hany : ∀ k : GoString, k ≠ [] →
          ((levelDels (reqL x fr ops)).map dIt ++ nest.map nIt ++
            (levelPuts (reqL x fr ops)).map pIt).any (fun a => a.1 k) =
            ((ops.filterMap (mItem x fr)).map wIt).any (fun a => a.1 k) ∧
          ((levelDels (reqL x fr ops)).map dIt ++ nest.map nIt ++
            (levelPuts (reqL x fr ops)).map pIt).any (fun a => a.2 k) =
            ((ops.filterMap (mItem x fr)).map wIt).any (fun a => a.2 k) := by
        intro k hk
        exact any_of_perm_norm hpm k hk
      refine ⟨fun k => ?_, fun k hk => ?_, hPne, fun d hd => ?_⟩
      · by_cases hk : k = []
        · subst hk
          constructor
          · intro h; exact absurd rfl (hPne [] h)
          · intro h
            rcases (u1 []).1 h with h | h
            · simp [zW] at h
            · obtain ⟨w, hw, hw'⟩ := List.any_eq_true.1 h
              exact absurd rfl (hne w hw [] (of_decide_eq_true hw'))
        · have h1 := (hany k hk).1
          rw [r1 k, u1 k]
          simp only [List.any_append, List.any_map, Function.comp_def, dIt, pIt, wIt] at h1
          simp only [zW, List.not_mem_nil, false_or]
          rw [← h1]
          simp
      · have h2 := (hany k hk).2
        rw [r2 k, u2 k]
        simp only [List.any_append, List.any_map, Function.comp_def, dIt, pIt, wIt, any_hits1] at h2
        rw [← h2]
        simp [delCovL, zW]
      · rcases r3 d hd with hd | ⟨r, hr, hd⟩
        · rw [levelDels_reqL x hx fr ops hops] at hd
          obtain ⟨op, hop, rfl⟩ := List.mem_map.1 hd
          obtain ⟨hmem, hk2⟩ := List.mem_filter.1 hop
          have hkey := wks_ne _ ((hx.ops op (hops op hmem)).2.2.2.2 (of_decide_eq_true hk2)).1
          exact ⟨_, by rw [(deleteWireOf_delOpts _ _ hkey).1]; exact hkey, rfl⟩
        · exact (hnok r hr).2 d (by rcases hd with hd | hd <;> simp [hd])
    · simp only [hpb, ↓reduceIte]
      have hs : (ivFinish (reqL x fr ops) nest).isSome = false := by
        cases h : (ivFinish (reqL x fr ops) nest).isSome
        · rfl
        · rw [hiff.1 h] at hpb; cases hpb
      refine ⟨hs, fun P D hPD => ?_⟩
      rw [hPD] at hs; cases hs
  · obtain ⟨op, hop, hn'⟩ : ∃ op ∈ ops, ¬ subOk x fr op :=
      Classical.byContradiction fun h => hall (fun op hop => Classical.byContradiction fun h' => h ⟨op, hop, h'⟩)
    rw [boFold_none x fr ops [] ⟨op, hop, hn'⟩]
    have hnone : ivNest (reqL x fr ops) = none := by
      cases h : ivNest (reqL x fr ops)
      · rfl
      · exact absurd (hN1.1 (by rw [h]; rfl)) hall
    rw [hnone]
    simp [boFin]

/-- **The handler's `checkIntervals` refuses a branch of a generated input exactly when the model's
`branchOk` does.** -/
theorem ivCheck_iff (x : InM) (hx : ChkOk x) (fr : Int) (ops : List TOp) (hops : OpsIn x ops) :
    (ivCheck (reqL x fr ops)).isSome = (branchOkL x fr ops).2 :=
  (iv_branch x hx _ fr ops rfl hops).1

/-- **The handler refuses a generated input's transaction exactly when the model refuses it for a
key written twice** (the model's `Fail 2`; a generated input is never too many operations). -/
theorem txnRefusal_iff (x : InM) (hx : ChkOk x) (htm : tooManyOpsL x (topTxL x) (W64 128) = false) :
    txnRefusal (txnWireOf (txnOfIn x)) =
      if ((branchOkL x (-1) x.thn).2 && (branchOkL x (-1) x.els).2) = true then none
      else some .duplicateKey := by
  rw [txnRefusal_genIn x hx htm]
  have hT := ivCheck_iff x hx (-1) x.thn (fun o h => List.mem_append_left _ (List.mem_append_left _ h))
  have hE := ivCheck_iff x hx (-1) x.els (fun o h => List.mem_append_left _ (List.mem_append_right _ h))
  cases h1 : ivCheck (reqL x (-1) x.thn) <;> cases h2 : ivCheck (reqL x (-1) x.els) <;>
    rw [h1] at hT <;> rw [h2] at hE <;> simp only [Option.isSome_none, Option.isSome_some] at hT hE <;>
    simp [← hT, ← hE]

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
