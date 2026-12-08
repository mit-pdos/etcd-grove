/-
Lean-first (no Rocq counterpart).

# txnwork: the server's range answer against the Go model's (kvscw, #84, 2026-12-06)

`callRange` sends `cli.Get(key, rangeOpts(end, o)...)` (`rangeW key e o`, the request the server
sees) and returns the reply's key-values, count and `More`; the model computes `rangeAll` on the store
(sorted by `sortKVs`, a merge sort, before the limit) and `rangeMatch` checks the reply against it.

- The sort: `sortKVsL` is a permutation (`sortKVsL_perm`) sorted by the target in the order
  (`sortKVsL_sorted`, `Rk`); two lists sorted by a target that are permutations of each other have
  the same target values in order (`Perm.eq_of_pairwise` on `tvK`, the target value).
- `rangeW_eq`: the request `cli.Get` sends (`rangeWireOf`) for `rangeOpts(end, o)`.
- **`range_refine`**: for options `Gen` draws (`optOkG`) and a key that is not empty, the reply the
  server gives at `σ` (`srvRangeOk`, `srvCount` with every key counted) passes `rangeMatch` against
  `rangeAll` on `gstOf σ`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Refine
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.StoreLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpTree

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork go_etcd_io.etcd.server.v3.etcdserver
open Std

section pure
variable [GooseExts]

/-! ## The target value -/

theorem ite_t {c : Prop} [Decidable c] {α : Sort _} (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

/-- **A key-value's sort-target value** (`tgtCmp`'s field: signed numbers, or strings). -/
def tvK (t : w64) (kv : KV) : Int ⊕ GoString :=
  if t = W64 1 then .inl (sint.Z kv.R'.Ver')
  else if t = W64 2 then .inl (sint.Z kv.R'.Create')
  else if t = W64 3 then .inl (sint.Z kv.R'.Mod')
  else if t = W64 4 then .inr kv.R'.Val'
  else .inr kv.Key'

/-- The order on target values (one side per target). -/
def leS : Int ⊕ GoString → Int ⊕ GoString → Prop
  | .inl a, .inl b => a ≤ b
  | .inr a, .inr b => go.GoStringLe a b
  | _, _ => False

theorem goStringLe_trans' {a b c : GoString} (h1 : go.GoStringLe a b) (h2 : go.GoStringLe b c) :
    go.GoStringLe a c := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (go.goStringLt_trans h1 h2)

theorem goStringLe_antisymm' {a b : GoString} (h1 : go.GoStringLe a b) (h2 : go.GoStringLe b a) :
    a = b := by
  rw [goStringLe_iff_not_lt] at h1 h2
  exact (go.goStringLt_eq_of_not_lt h2 h1)

theorem leS_antisymm {x y : Int ⊕ GoString} (h1 : leS x y) (h2 : leS y x) : x = y := by
  cases x <;> cases y <;> simp only [leS] at h1 h2
  · congr 1; omega
  · exact congrArg _ (goStringLe_antisymm' h1 h2)

theorem leS_refl_inr (a : GoString) : leS (.inr a) (.inr a) := Or.inl rfl

theorem cmpZ_isLE (x y : Int) : (cmpZ x y).isLE = true ↔ x ≤ y := by
  unfold cmpZ; split <;> (try split) <;> simp <;> omega

theorem cmpS_isLE (a b : GoString) : (cmpS a b).isLE = true ↔ go.GoStringLe a b := by
  rw [goStringLe_iff_not_lt]
  unfold cmpS
  by_cases h1 : go.GoStringLt a b
  · simp [h1, go.goStringLt_asymm h1]
  · by_cases h2 : go.GoStringLt b a <;> simp [h1, h2]

theorem cmpZ_eq (x y : Int) : cmpZ x y = .eq ↔ x = y := by
  unfold cmpZ; split <;> (try split) <;> simp <;> omega

theorem cmpS_eq (a b : GoString) : cmpS a b = .eq ↔ a = b := by
  constructor
  · exact LawfulEqCmp.eq_of_compare (cmp := cmpS)
  · rintro rfl; exact ReflCmp.compare_self (cmp := cmpS)

/-- `tgtCmp`'s order is the target values'. -/
theorem tgtCmpL_isLE (a b : KV) (t : w64) : (tgtCmpL a b t).isLE = true ↔ leS (tvK t a) (tvK t b) := by
  unfold tgtCmpL tvK
  by_cases h1 : t = W64 1
  · simp only [ite_false, ↓reduceIte, ite_t h1]
    first | exact cmpZ_isLE _ _ | exact cmpS_isLE _ _
  by_cases h2 : t = W64 2
  · simp only [h1, ite_false, ↓reduceIte, ite_t h2]
    first | exact cmpZ_isLE _ _ | exact cmpS_isLE _ _
  by_cases h3 : t = W64 3
  · simp only [h1, h2, ite_false, ↓reduceIte, ite_t h3]
    first | exact cmpZ_isLE _ _ | exact cmpS_isLE _ _
  by_cases h4 : t = W64 4
  · simp only [h1, h2, h3, ite_false, ↓reduceIte, ite_t h4]
    first | exact cmpZ_isLE _ _ | exact cmpS_isLE _ _
  simp only [h1, h2, h3, h4, ite_true, ite_false, ↓reduceIte]
  first | exact cmpZ_isLE _ _ | exact cmpS_isLE _ _

theorem tgtCmpL_eq (a b : KV) (t : w64) : tgtCmpL a b t = .eq ↔ tvK t a = tvK t b := by
  unfold tgtCmpL tvK
  by_cases h1 : t = W64 1
  · simp only [ite_false, ↓reduceIte, ite_t h1]
    first | (rw [cmpW, cmpZ_eq]; simp) | (rw [cmpS_eq]; simp)
  by_cases h2 : t = W64 2
  · simp only [h1, ite_false, ↓reduceIte, ite_t h2]
    first | (rw [cmpW, cmpZ_eq]; simp) | (rw [cmpS_eq]; simp)
  by_cases h3 : t = W64 3
  · simp only [h1, h2, ite_false, ↓reduceIte, ite_t h3]
    first | (rw [cmpW, cmpZ_eq]; simp) | (rw [cmpS_eq]; simp)
  by_cases h4 : t = W64 4
  · simp only [h1, h2, h3, ite_false, ↓reduceIte, ite_t h4]
    first | (rw [cmpW, cmpZ_eq]; simp) | (rw [cmpS_eq]; simp)
  simp only [h1, h2, h3, h4, ite_true, ite_false, ↓reduceIte]
  first | (rw [cmpW, cmpZ_eq]; simp) | (rw [cmpS_eq]; simp)

theorem tgtCmpL_swap (a b : KV) (t : w64) : tgtCmpL a b t = (tgtCmpL b a t).swap := by
  unfold tgtCmpL
  by_cases h1 : t = W64 1
  · simp only [ite_false, ↓reduceIte, ite_t h1]
    first | exact OrientedCmp.eq_swap (cmp := cmpW) | exact OrientedCmp.eq_swap (cmp := cmpS)
  by_cases h2 : t = W64 2
  · simp only [h1, ite_false, ↓reduceIte, ite_t h2]
    first | exact OrientedCmp.eq_swap (cmp := cmpW) | exact OrientedCmp.eq_swap (cmp := cmpS)
  by_cases h3 : t = W64 3
  · simp only [h1, h2, ite_false, ↓reduceIte, ite_t h3]
    first | exact OrientedCmp.eq_swap (cmp := cmpW) | exact OrientedCmp.eq_swap (cmp := cmpS)
  by_cases h4 : t = W64 4
  · simp only [h1, h2, h3, ite_false, ↓reduceIte, ite_t h4]
    first | exact OrientedCmp.eq_swap (cmp := cmpW) | exact OrientedCmp.eq_swap (cmp := cmpS)
  simp only [h1, h2, h3, h4, ite_true, ite_false, ↓reduceIte]
  first | exact OrientedCmp.eq_swap (cmp := cmpW) | exact OrientedCmp.eq_swap (cmp := cmpS)

theorem leS_trans_tv {t : w64} {a b c : KV} (h1' : leS (tvK t a) (tvK t b)) (h2' : leS (tvK t b) (tvK t c)) :
    leS (tvK t a) (tvK t c) := by
  unfold tvK at *
  by_cases h1 : t = W64 1
  · simp only [ite_false, ↓reduceIte, ite_t h1] at h1' h2' ⊢
    simp only [leS] at h1' h2' ⊢; first | omega | exact goStringLe_trans' h1' h2'
  by_cases h2 : t = W64 2
  · simp only [h1, ite_false, ↓reduceIte, ite_t h2] at h1' h2' ⊢
    simp only [leS] at h1' h2' ⊢; first | omega | exact goStringLe_trans' h1' h2'
  by_cases h3 : t = W64 3
  · simp only [h1, h2, ite_false, ↓reduceIte, ite_t h3] at h1' h2' ⊢
    simp only [leS] at h1' h2' ⊢; first | omega | exact goStringLe_trans' h1' h2'
  by_cases h4 : t = W64 4
  · simp only [h1, h2, h3, ite_false, ↓reduceIte, ite_t h4] at h1' h2' ⊢
    simp only [leS] at h1' h2' ⊢; first | omega | exact goStringLe_trans' h1' h2'
  simp only [h1, h2, h3, h4, ite_true, ite_false, ↓reduceIte] at h1' h2' ⊢
  simp only [leS] at h1' h2' ⊢; first | omega | exact goStringLe_trans' h1' h2'

/-- The server's order (`kvLeBy`) is the target values' of the key-values' models. -/
theorem kvLeBy_iff (t : w64) (a b : EtcdKv) : kvLeBy t a b ↔ leS (tvK t (kvOfE a)) (tvK t (kvOfE b)) := by
  unfold kvLeBy tvK kvOfE
  by_cases h1 : t = W64 1
  · simp only [ite_false, ↓reduceIte, ite_t h1]
    simp only [leS]
  by_cases h2 : t = W64 2
  · simp only [h1, ite_false, ↓reduceIte, ite_t h2]
    simp only [leS]
  by_cases h3 : t = W64 3
  · simp only [h1, h2, ite_false, ↓reduceIte, ite_t h3]
    simp only [leS]
  by_cases h4 : t = W64 4
  · simp only [h1, h2, h3, ite_false, ↓reduceIte, ite_t h4]
    simp only [leS]
  simp only [h1, h2, h3, h4, ite_true, ite_false, ↓reduceIte]
  simp only [leS]

/-! ## The merge sort -/

/-- The model's sort comparison: by the target, reversed for a descending order. -/
def ordCmp (t ord : w64) (a b : KV) : Ordering := if ord = W64 2 then tgtCmpL b a t else tgtCmpL a b t

/-- Sorted no later than, in the model's sort. -/
def Rk (t ord : w64) (a b : KV) : Prop := (ordCmp t ord a b).isLE = true

theorem Rk_iff (t ord : w64) (a b : KV) :
    Rk t ord a b ↔ (if ord = W64 2 then leS (tvK t b) (tvK t a) else leS (tvK t a) (tvK t b)) := by
  unfold Rk ordCmp
  split <;> exact tgtCmpL_isLE _ _ _

theorem Rk_trans {t ord : w64} {a b c : KV} (h1 : Rk t ord a b) (h2 : Rk t ord b c) : Rk t ord a c := by
  rw [Rk_iff] at *
  by_cases ho : ord = W64 2
  · simp only [ho, ite_true] at h1 h2 ⊢; exact leS_trans_tv h2 h1
  · simp only [ho, ite_false] at h1 h2 ⊢; exact leS_trans_tv h1 h2

theorem mergeC_eq (t ord : w64) (x y : KV) :
    (if ord = W64 2 then (tgtCmpL y x t).swap else tgtCmpL y x t) = ordCmp t ord y x := by
  unfold ordCmp
  split
  · exact (tgtCmpL_swap x y t).symm
  · rfl

theorem ordCmp_swap (t ord : w64) (a b : KV) : ordCmp t ord a b = (ordCmp t ord b a).swap := by
  unfold ordCmp
  split <;> exact tgtCmpL_swap _ _ _

theorem Rk_of_lt {t ord : w64} {a b : KV} (h : ordCmp t ord a b = .lt) : Rk t ord a b := by
  unfold Rk; rw [h]; rfl

theorem Rk_of_not_lt {t ord : w64} {a b : KV} (h : ¬ ordCmp t ord b a = .lt) : Rk t ord a b := by
  unfold Rk; rw [ordCmp_swap]
  cases hc : ordCmp t ord b a <;> simp_all [Ordering.swap]

theorem mergeL_perm (t o : w64) : ∀ (xs ys : List KV), (mergeL t o xs ys).Perm (xs ++ ys)
  | [], ys => by rw [mergeL_nil_left]; rfl
  | x :: xs, [] => by rw [mergeL_nil_right, List.append_nil]
  | x :: xs, y :: ys => by
    rw [mergeL_cons, mergeC_eq]
    split
    · exact ((mergeL_perm t o (x :: xs) ys).cons y).trans (List.perm_middle (l₁ := x :: xs)).symm
    · exact (mergeL_perm t o xs (y :: ys)).cons x
termination_by xs ys => xs.length + ys.length

theorem mergeL_sorted (t o : w64) : ∀ (xs ys : List KV), xs.Pairwise (Rk t o) → ys.Pairwise (Rk t o) →
    (mergeL t o xs ys).Pairwise (Rk t o)
  | [], ys, _, hy => by rw [mergeL_nil_left]; exact hy
  | x :: xs, [], hx, _ => by rw [mergeL_nil_right]; exact hx
  | x :: xs, y :: ys, hx, hy => by
    rw [mergeL_cons, mergeC_eq]
    split
    · rename_i hc
      have hyx : Rk t o y x := Rk_of_lt hc
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, mergeL_sorted t o (x :: xs) ys hx hy.of_cons⟩
      rcases List.mem_append.1 ((mergeL_perm t o (x :: xs) ys).subset hz) with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hyx
        · exact Rk_trans hyx ((List.pairwise_cons.1 hx).1 z h)
      · exact (List.pairwise_cons.1 hy).1 z h
    · rename_i hc
      have hxy : Rk t o x y := Rk_of_not_lt hc
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, mergeL_sorted t o xs (y :: ys) hx.of_cons hy⟩
      rcases List.mem_append.1 ((mergeL_perm t o xs (y :: ys)).subset hz) with h | h
      · exact (List.pairwise_cons.1 hx).1 z h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hxy
        · exact Rk_trans hxy ((List.pairwise_cons.1 hy).1 z h)
termination_by xs ys => xs.length + ys.length

theorem sortKVsL_perm (t o : w64) (kvs : List KV) : (sortKVsL kvs t o).Perm kvs := by
  by_cases h : kvs.length ≤ 1
  · rw [sortKVsL_short kvs t o h]
  · rw [sortKVsL_long kvs t o h]
    have h1 := sortKVsL_perm t o (kvs.take (kvs.length / 2))
    have h2 := sortKVsL_perm t o (kvs.drop (kvs.length / 2))
    refine (mergeL_perm t o _ _).trans ((h1.append h2).trans ?_)
    rw [List.take_append_drop]
termination_by kvs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

theorem sortKVsL_sorted (t o : w64) (kvs : List KV) : (sortKVsL kvs t o).Pairwise (Rk t o) := by
  by_cases h : kvs.length ≤ 1
  · rw [sortKVsL_short kvs t o h]
    match kvs, h with
    | [], _ => exact List.Pairwise.nil
    | [_], _ => exact List.pairwise_singleton _ _
  · rw [sortKVsL_long kvs t o h]
    exact mergeL_sorted t o _ _ (sortKVsL_sorted t o _) (sortKVsL_sorted t o _)
termination_by kvs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ## The request -/

/-- The sort order `WithSort` keeps (a sort by key in ascending order is none). -/
def sortOrdM (o : ROpt) : w64 := if o.Target' = W64 0 ∧ o.Order' = W64 1 then W64 0 else o.Order'

/-- **The range request `cli.Get(key, rangeOpts(e, o)...)` sends.** -/
abbrev rangeW (key e : GoString) (o : ROpt) : OpFull := rangeWireOf (opGetModel key (rangeOptsM e o))

theorem rangeW_eq (key e : GoString) (o : ROpt) (hk : key ≠ []) :
    rangeW key e o = txn.rangeOpOf key e (W64 0) (if 0 < sint.Z o.Limit' then o.Limit' else W64 0)
      (W32 (sint.Z (sortOrdM o))) (W32 (sint.Z o.Target')) false o.KeysOnly' false (W64 0) (W64 0)
      (W64 0) (W64 0) := by
  unfold rangeW rangeOptsM endOptsM
  by_cases h1 : e = fromKeyS
  · subst h1
    by_cases hl : 0 < sint.Z o.Limit' <;> cases hko : o.KeysOnly' <;>
      simp [hl, hko, rangeWireOf, opGetModel, opFold, OpFull.getInit, withFromKeyM, withSortM,
        withLimitM, withKeysOnlyM, sortOrderWire, sortTargetWire, sortOrdM, hk, fromKeyS, OpFull.newOp, OpModel.zero]
  · by_cases h2 : e = []
    · subst h2
      by_cases hl : 0 < sint.Z o.Limit' <;> cases hko : o.KeysOnly' <;>
        simp [hl, hko, rangeWireOf, opGetModel, opFold, OpFull.getInit, withSortM, OpFull.newOp,
          OpModel.zero, withLimitM, withKeysOnlyM, sortOrderWire, sortTargetWire, sortOrdM, fromKeyS]
    · by_cases hl : 0 < sint.Z o.Limit' <;> cases hko : o.KeysOnly' <;>
        simp [h1, h2, hl, hko, rangeWireOf, opGetModel, opFold, OpFull.getInit, withRangeM, withSortM,
          withLimitM, withKeysOnlyM, sortOrderWire, sortTargetWire, sortOrdM, OpFull.newOp, OpModel.zero]

theorem w01 : (W64 0 : w64) ≠ W64 1 := by decide
theorem w02 : (W64 0 : w64) ≠ W64 2 := by decide
theorem w12 : (W64 1 : w64) ≠ W64 2 := by decide
theorem w10 : (W64 1 : w64) ≠ W64 0 := by decide
theorem w20 : (W64 2 : w64) ≠ W64 0 := by decide
theorem w21 : (W64 2 : w64) ≠ W64 1 := by decide

theorem small3 (x : w64) (h0 : 0 ≤ sint.Z x) (h1 : sint.Z x < 3) : x = W64 0 ∨ x = W64 1 ∨ x = W64 2 := by
  rcases (show sint.Z x = 0 ∨ sint.Z x = 1 ∨ sint.Z x = 2 by omega) with h | h | h
  · left; word
  · right; left; word
  · right; right; word

theorem w32_small (x : w64) (h0 : 0 ≤ sint.Z x) (h1 : sint.Z x < 5) :
    W64 (sint.Z (W32 (sint.Z x))) = x ∧ (W32 (sint.Z x) = W32 0 ↔ x = W64 0) := by
  constructor
  · word
  · constructor
    · intro h; word
    · intro h; subst h; rfl

theorem sortOrdM_bounds (o : ROpt) (h0 : 0 ≤ sint.Z o.Order') (h1 : sint.Z o.Order' < 3) :
    0 ≤ sint.Z (sortOrdM o) ∧ sint.Z (sortOrdM o) < 5 := by
  unfold sortOrdM; split
  · simp
  · omega

theorem zs0 : sint.Z (W64 0) = 0 := by word
theorem zt0 : sint.Z (W32 0) = 0 := by word
theorem zs1 : sint.Z (W64 1) = 1 := by word
theorem zt1 : sint.Z (W32 1) = 1 := by word
theorem zs2 : sint.Z (W64 2) = 2 := by word
theorem zt2 : sint.Z (W32 2) = 2 := by word
theorem zs3 : sint.Z (W64 3) = 3 := by word
theorem zt3 : sint.Z (W32 3) = 3 := by word
theorem zs4 : sint.Z (W64 4) = 4 := by word
theorem zt4 : sint.Z (W32 4) = 4 := by word

theorem zn0 : sint.Z (0#64 : w64) = 0 := by word
theorem zn1 : sint.Z (1#64 : w64) = 1 := by word
theorem zn2 : sint.Z (2#64 : w64) = 2 := by word
theorem zn3 : sint.Z (3#64 : w64) = 3 := by word
theorem zn4 : sint.Z (4#64 : w64) = 4 := by word

theorem zm0 : sint.Z (0#32 : w32) = 0 := by word
theorem zm1 : sint.Z (1#32 : w32) = 1 := by word
theorem zm2 : sint.Z (2#32 : w32) = 2 := by word
theorem zm3 : sint.Z (3#32 : w32) = 3 := by word
theorem zm4 : sint.Z (4#32 : w32) = 4 := by word

theorem small5 (x : w64) (h0 : 0 ≤ sint.Z x) (h1 : sint.Z x < 5) :
    x = W64 0 ∨ x = W64 1 ∨ x = W64 2 ∨ x = W64 3 ∨ x = W64 4 := by
  rcases (show sint.Z x = 0 ∨ sint.Z x = 1 ∨ sint.Z x = 2 ∨ sint.Z x = 3 ∨ sint.Z x = 4 by omega)
    with h | h | h | h | h
  · left; word
  · right; left; word
  · right; right; left; word
  · right; right; right; left; word
  · right; right; right; right; word

/-- The request's fields, for options `Gen` draws. -/
structure RangeWOk (key e : GoString) (o : ROpt) (rw : OpFull) : Prop where
  key : rw.key = key
  rangeEnd : rw.base.rangeEnd = e
  countOnly : rw.base.countOnly = false
  rev : rw.base.rev = W64 0
  limit : rw.base.limit = o.Limit'
  keysOnly : rw.keysOnly = o.KeysOnly'
  target : rw.sortTarget = o.Target'
  eff : rw.effSortOrder = effOrderL o
  lim : txn.rangeLimitOf rw =
    if effOrderL o = W64 0 ∧ 0 < sint.Z o.Limit' then o.Limit' + W64 1 else W64 0
  filt : ∀ v, kvFilterOk rw v = true
  serializable : rw.base.serializable = false

theorem eff_calc (key e : GoString) (T O L : w64) (K : Bool) (hT0 : 0 ≤ sint.Z T) (hT1 : sint.Z T < 5)
    (hO0 : 0 ≤ sint.Z O) (hO1 : sint.Z O < 3) :
    OpFull.effSortOrder (txn.rangeOpOf key e (W64 0) L
      (W32 (sint.Z (sortOrdM { Target' := T, Order' := O, Limit' := L, KeysOnly' := K })))
      (W32 (sint.Z T)) false K false (W64 0) (W64 0) (W64 0) (W64 0)) =
      effOrderL { Target' := T, Order' := O, Limit' := L, KeysOnly' := K } := by
  rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
    simp only [OpFull.effSortOrder, txn.rangeOpOf, effOrderL, sortOrdM, zs0, zs1, zs2, zs3, zs4, zt0, zt1, zt2, zt3, zt4] <;> simp [zn0, zn1, zn2, zn3, zn4, zm0, zm1, zm2, zm3, zm4]

theorem lim_calc (key e : GoString) (T O L : w64) (K : Bool) (hT0 : 0 ≤ sint.Z T) (hT1 : sint.Z T < 5)
    (hO0 : 0 ≤ sint.Z O) (hO1 : sint.Z O < 3) (hL0 : 0 ≤ sint.Z L) (hL1 : sint.Z L ≤ 1024) :
    txn.rangeLimitOf (txn.rangeOpOf key e (W64 0) L
      (W32 (sint.Z (sortOrdM { Target' := T, Order' := O, Limit' := L, KeysOnly' := K })))
      (W32 (sint.Z T)) false K false (W64 0) (W64 0) (W64 0) (W64 0)) =
      if effOrderL { Target' := T, Order' := O, Limit' := L, KeysOnly' := K } = W64 0 ∧ 0 < sint.Z L
      then L + W64 1 else W64 0 := by
  have hl : 0 < sint.Z L → sint.Z L < 9223372036854775807 := fun _ => by omega
  by_cases h0 : 0 < sint.Z L
  · have h1 := hl h0
    rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
      simp only [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.isDefaultOrd, txn.hasRevFilters,
        txn.rangeOpOf, effOrderL, sortOrdM, zs0, zs1, zs2, zs3, zs4, zt0, zt1, zt2, zt3, zt4] <;> simp [h0, h1, zn0, zn1, zn2, zn3, zn4, zm0, zm1, zm2, zm3, zm4]
  · have hz : L = W64 0 := by word
    subst hz
    rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
      simp only [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.isDefaultOrd, txn.hasRevFilters,
        txn.rangeOpOf, effOrderL, sortOrdM, zs0, zs1, zs2, zs3, zs4, zt0, zt1, zt2, zt3, zt4] <;> simp [zn0, zn1, zn2, zn3, zn4, zm0, zm1, zm2, zm3, zm4]

theorem effOrderL_cases (o : ROpt) (ho : optOkG o) :
    (effOrderL o = W64 0 ∧ o.Target' = W64 0 ∧ sortOrdM o = W64 0) ∨
      ((effOrderL o = W64 1 ∨ effOrderL o = W64 2) ∧ ¬ (o.Target' = W64 0 ∧ sortOrdM o = W64 0)) := by
  obtain ⟨hT0, hT1, hO0, hO1, -⟩ := ho
  obtain ⟨T, O, L, K⟩ := o
  simp only at hT0 hT1 hO0 hO1
  rcases small5 T hT0 hT1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases small3 O hO0 hO1 with rfl | rfl | rfl <;>
    simp [effOrderL, sortOrdM]

theorem rangeW_ok (key e : GoString) (o : ROpt) (hk : key ≠ []) (ho : optOkG o) :
    RangeWOk key e o (rangeW key e o) := by
  obtain ⟨hT0, hT1, hO0, hO1, hL0, hL1, -⟩ := ho
  have hT := w32_small o.Target' hT0 hT1
  have hlim : (if 0 < sint.Z o.Limit' then o.Limit' else W64 0) = o.Limit' := by
    split
    · rfl
    · word
  rw [rangeW_eq key e o hk, hlim]
  obtain ⟨T, O, L, K⟩ := o
  exact ⟨by simp [txn.rangeOpOf], by simp [txn.rangeOpOf], by simp [txn.rangeOpOf],
    by simp [txn.rangeOpOf], by simp [txn.rangeOpOf], by simp [txn.rangeOpOf],
    by simp only at hT; simp only [txn.rangeOpOf]; exact hT.1, eff_calc key e T O L K hT0 hT1 hO0 hO1,
    lim_calc key e T O L K hT0 hT1 hO0 hO1 hL0 hL1, fun v => by simp [kvFilterOk, txn.rangeOpOf],
    by simp [txn.rangeOpOf]⟩

/-! ## Keys-only -/

/-- A key-value without its value. -/
def blk (kv : KV) : KV := ⟨kv.Key', { kv.R' with Val' := [] }⟩

/-- Keys-only's effect on a key-value. -/
def bko (ko : Bool) (kv : KV) : KV := if ko then blk kv else kv

theorem keysOnly_map (ko : Bool) (l : List KV) :
    (if ko then l.map (fun kv => (⟨kv.Key', { kv.R' with Val' := [] }⟩ : KV)) else l) =
      l.map (bko ko) := by
  cases ko
  · have : bko false = id := by funext kv; rfl
    simp [this]
  · simp [bko, blk]

theorem bko_key (ko : Bool) (kv : KV) : (bko ko kv).Key' = kv.Key' := by
  cases ko <;> rfl

theorem tvK_blk (t : w64) (kv : KV) : tvK t (blk kv) = if t = W64 4 then .inr [] else tvK t kv := by
  by_cases h4 : t = W64 4
  · subst h4; simp [tvK, blk]
  · simp at h4; simp [tvK, blk, h4]

theorem tvK_bko (t : w64) (ko : Bool) (kv : KV) :
    tvK t (bko ko kv) = if ko = true ∧ t = W64 4 then .inr [] else tvK t kv := by
  cases ko
  · simp [bko]
  · simp only [bko, ite_true, tvK_blk, true_and]

/-- What the server answers for a key-value it read: the model's under keys-only. -/
theorem kvOfE_resp_read (rw : OpFull) (v : EtcdKv) :
    kvOfE (txn.respKv rw (txn.kvRead (txn.fastKeysOnly rw) v)) = bko rw.keysOnly (kvOfE v) := by
  unfold txn.respKv txn.kvRead txn.fastKeysOnly
  cases hk : rw.keysOnly
  · simp [bko]
  · by_cases hf : rw.sortTarget = W64 4 <;> simp at hf <;> simp [hf, bko, blk, kvOfE]

theorem tvK_resp (rw : OpFull) (t : w64) (w : EtcdKv) :
    tvK t (kvOfE (txn.respKv rw w)) =
      if rw.keysOnly = true ∧ t = W64 4 then .inr [] else tvK t (kvOfE w) := by
  unfold txn.respKv
  cases hk : rw.keysOnly
  · simp
  · have : kvOfE { w with value := [] } = blk (kvOfE w) := rfl
    simp only [ite_true, this, tvK_blk, true_and]

/-! ## Sorted lists -/

/-- The target values' order in the sort's direction. -/
def leO (ord : w64) (x y : Int ⊕ GoString) : Prop := if ord = W64 2 then leS y x else leS x y

theorem leO_antisymm {ord : w64} {x y : Int ⊕ GoString} (h1 : leO ord x y) (h2 : leO ord y x) :
    x = y := by
  unfold leO at h1 h2
  by_cases ho : ord = W64 2
  · simp only [ho, ite_true] at h1 h2; exact leS_antisymm h2 h1
  · simp only [ho, ite_false] at h1 h2; exact leS_antisymm h1 h2

theorem leO_inr_refl (ord : w64) (a : GoString) : leO ord (.inr a) (.inr a) := by
  unfold leO; split <;> exact leS_refl_inr a

theorem pairwise_tv {α : Type} (l : List α) (f : α → KV) (g : α → Int ⊕ GoString) (c : Prop)
    [Decidable c] (t ord : w64) (hf : ∀ a, tvK t (f a) = if c then .inr [] else g a)
    (hl : l.Pairwise (fun a b => leO ord (g a) (g b))) :
    (l.map f).Pairwise (fun a b => leO ord (tvK t a) (tvK t b)) := by
  rw [List.pairwise_map]
  refine hl.imp (fun {a b} h => ?_)
  rw [hf a, hf b]
  split
  · exact leO_inr_refl ord []
  · exact h

theorem eq_of_mem_key : ∀ (Y : List KV), (Y.map KV.Key').Nodup →
    ∀ a ∈ Y, ∀ b ∈ Y, a.Key' = b.Key' → a = b
  | [], _, a, ha, _, _, _ => absurd ha (List.not_mem_nil)
  | y :: Y, hn, a, ha, b, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with h1 | ha' <;> rcases List.mem_cons.1 hb with h2 | hb'
    · rw [h1, h2]
    · subst h1
      exact absurd (hab ▸ List.mem_map_of_mem (f := KV.Key') hb') hn.1
    · subst h2
      exact absurd (hab.symm ▸ List.mem_map_of_mem (f := KV.Key') ha') hn.1
    · exact eq_of_mem_key Y hn.2 a ha' b hb' hab

theorem getD_lt {α : Type} (l : List α) (d : α) (i : Nat) (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem tvK_zero (kv : KV) : tvK (W64 0) kv = .inr kv.Key' := by
  simp [tvK]

/-- **`rangeMatch` of a prefix**: the reply's key-values `G` cut at the limit, against the model's
`A`, of the same length, with the same target values in order (the same key-values if sorted by
key), each one of the model's, with distinct keys. -/
theorem rangeMatch_take (o : ROpt) (G A : List KV) (gc : w64) (gm : Bool)
    (hA : A.length < 2 ^ 63) (hGA : G.length = A.length)
    (hgc : gc = W64 (A.length : Int))
    (hgm : gm = decide (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < A.length))
    (htv : G.map (tvK o.Target') = A.map (tvK o.Target')) (hT0 : o.Target' = W64 0 → G = A)
    (hmem : ∀ x ∈ G, x ∈ A) (hnd : (G.map KV.Key').Nodup) :
    rangeMatchL o (G.take (if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < A.length then
        (sint.Z o.Limit').toNat else A.length)) gc gm A (W64 (A.length : Int))
      (moreL o (W64 (A.length : Int))) = true := by
  have hz : sint.Z (W64 (A.length : Int)) = A.length := by word
  unfold rangeMatchL moreL
  rw [hz]
  simp only [decide_eq_true_eq]
  generalize hn : (if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < A.length then
        (sint.Z o.Limit').toNat else A.length) = n
  have hnl : n ≤ G.length := by
    rw [← hn, hGA]; split
    · omega
    · exact Nat.le_refl _
  refine ⟨hgc, ?_, ?_, ?_⟩
  · rw [hgm]; by_cases h : 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < A.length <;> simp [h] <;> omega
  · rw [List.length_take, Nat.min_eq_left hnl, ← hn]
  · intro i hi
    rw [List.length_take] at hi
    have hiG : i < G.length := by omega
    have hiA : i < A.length := by omega
    rw [getD_lt _ _ i (by rw [List.length_take]; omega), getD_lt A _ i hiA, List.getElem_take]
    have hti : tvK o.Target' G[i] = tvK o.Target' A[i] := by
      have := congrArg (fun l => l[i]?) htv
      simp only [List.getElem?_map, List.getElem?_eq_getElem hiG, List.getElem?_eq_getElem hiA,
        Option.map_some, Option.some.injEq] at this
      exact this
    refine ⟨(tgtCmpL_eq _ _ _).2 hti, ?_⟩
    split
    · rename_i h0
      have := hT0 h0
      subst this
      rfl
    · refine ⟨hmem _ (List.getElem_mem hiG), fun j hj => ?_⟩
      rw [getD_lt _ _ j (by rw [List.length_take]; omega), List.getElem_take]
      intro hk
      have hj' : j < G.length := by omega
      have h2 := hnd.eq_of_getElem_eq (by simpa using hj') (by simpa using hiG)
        (by simpa using hk)
      omega

/-! ## The refinement -/

/-- The model's range on `gstOf σ`: the key-values of the range the request reads, sorted if the
order is not the key's, keys-only applied. -/
theorem rangeAllL_gstOf (σ : KVState) (key e : GoString) (o : ROpt) (rw : OpFull)
    (hw : RangeWOk key e o rw) :
    rangeAllL (gstOf σ).kvs key e o =
      (((if effOrderL o ≠ W64 0 then sortKVsL ((rangeIn σ.kvs rw).map kvOfE) o.Target' (effOrderL o)
          else (rangeIn σ.kvs rw).map kvOfE)).map (bko o.KeysOnly'),
       W64 ((((if effOrderL o ≠ W64 0 then sortKVsL ((rangeIn σ.kvs rw).map kvOfE) o.Target' (effOrderL o)
          else (rangeIn σ.kvs rw).map kvOfE)).map (bko o.KeysOnly')).length : Int)) := by
  have hX : (((gstOf σ).kvs.filter (fun x => inRangeL x.key' key e)).map
      (fun x => (⟨x.key', x.r'⟩ : KV))) = (rangeIn σ.kvs rw).map kvOfE := by
    unfold gstOf rangeIn
    rw [hw.key, hw.rangeEnd, List.filter_map, List.map_map]
    congr 1
  unfold rangeAllL
  simp only
  rw [hX, keysOnly_map]

theorem trunc_take {α β : Type} (Z : List α) (g : α → β) (L : Int) (hL0 : 0 ≤ L) :
    ((if 0 < L then Z.take (L.toNat + 1) else Z).take
        (if 0 < L ∧ L < (if 0 < L then Z.take (L.toNat + 1) else Z).length then L.toNat
         else (if 0 < L then Z.take (L.toNat + 1) else Z).length)).map g =
      (Z.map g).take (if 0 < L ∧ L < (Z.map g).length then L.toNat else (Z.map g).length) ∧
    decide (0 < L ∧ L < ((if 0 < L then Z.take (L.toNat + 1) else Z).length : Int)) =
      decide (0 < L ∧ L < ((Z.map g).length : Int)) := by
  by_cases hlp : 0 < L
  · have hlen : (Z.take (L.toNat + 1)).length = min (L.toNat + 1) Z.length := List.length_take
    simp only [hlp, ite_true, true_and]
    by_cases h : L < Z.length
    · have h1 : L < ((Z.take (L.toNat + 1)).length : Int) := by rw [hlen]; omega
      have h2 : L < ((Z.map g).length : Int) := by rw [List.length_map]; exact h
      simp only [h1, h2, ite_true, decide_true, and_true]
      rw [List.take_take, List.map_take, Nat.min_eq_left (by omega)]
    · have h1 : ¬ L < ((Z.take (L.toNat + 1)).length : Int) := by rw [hlen]; omega
      have h2 : ¬ L < ((Z.map g).length : Int) := by rw [List.length_map]; exact h
      simp only [h1, h2, ite_false, decide_false, and_true]
      rw [List.take_length, List.take_length, List.take_of_length_le (by omega)]
  · simp only [hlp, ite_false, false_and, decide_false, and_true]
    rw [List.take_length, List.take_length]

theorem totalOf_true (lim : Option Nat) (n : Nat) : mvcc.totalOf lim true n = n := by
  cases lim <;> rfl

/-- **The server's range answer passes `rangeMatch` against the model's** (see the file header). -/
theorem range_refine (σ : KVState) (key e : GoString) (o : ROpt) (hk : key ≠ []) (ho : optOkG o)
    (hlen : σ.kvs.length < 2 ^ 63) (m : RangeRespM)
    (hok : txn.srvRangeOk (rangeW key e o) σ.kvs m.kvs m.more)
    (hc : m.count = txn.srvCount (rangeW key e o) σ.kvs true) :
    rangeMatchL o (m.kvs.map kvOfE) m.count m.more (rangeAllL (gstOf σ).kvs key e o).1
      (rangeAllL (gstOf σ).kvs key e o).2 (moreL o (rangeAllL (gstOf σ).kvs key e o).2) = true := by
  have hw := rangeW_ok key e o hk ho
  generalize rangeW key e o = rw at hw hok hc
  rw [rangeAllL_gstOf σ key e o rw hw]
  simp only
  -- the range's key-values: sorted keys
  have hsk : (σ.kvs.map EtcdKv.key).Pairwise go.GoStringLt := by
    have := keysSorted_gstOf σ
    unfold KeysSorted gstOf at this
    rw [List.pairwise_map] at this ⊢
    exact this
  generalize hR : rangeIn σ.kvs rw = R
  have hRsub : (R.map EtcdKv.key).Sublist (σ.kvs.map EtcdKv.key) := by
    rw [← hR]; exact (List.filter_sublist).map _
  have hRnd : (R.map EtcdKv.key).Nodup :=
    (hsk.imp (by intro a b h he; subst he; exact go.goStringLt_irrefl _ h)).sublist hRsub
  have hRlen : R.length < 2 ^ 63 := Nat.lt_of_le_of_lt (by simpa using hRsub.length_le) hlen
  generalize hX : R.map kvOfE = X
  have hXnd : ((X.map (bko o.KeysOnly')).map KV.Key').Nodup := by
    rw [← hX, List.map_map, List.map_map]
    have : (KV.Key' ∘ bko o.KeysOnly') ∘ kvOfE = EtcdKv.key := by
      funext v; simp only [Function.comp, bko_key]; rfl
    rw [this]; exact hRnd
  have hXlen : X.length = R.length := by rw [← hX, List.length_map]
  -- the server's pieces
  obtain ⟨l, hsort, hmore, hkvs⟩ := hok
  have hpre : txn.srvPre rw σ.kvs =
      (mvcc.takeLimit (mvcc.limitOf (txn.rangeLimitOf rw)) R).map (txn.kvRead (txn.fastKeysOnly rw)) := by
    unfold txn.srvPre
    rw [hw.countOnly, hR]
    simp only [Bool.false_eq_true, ite_false]
    exact List.filter_eq_self.2 (fun v _ => hw.filt v)
  rw [hpre] at hsort
  have hcount : m.count = W64 (R.length : Int) := by
    rw [hc]; unfold txn.srvCount; rw [hw.countOnly, hR]
    simp only [Bool.false_eq_true, ite_false, totalOf_true]
  have hfun : (fun v => kvOfE (txn.respKv rw (txn.kvRead (txn.fastKeysOnly rw) v))) =
      (fun v => bko o.KeysOnly' (kvOfE v)) := by
    funext v; rw [kvOfE_resp_read, hw.keysOnly]
  have hL0 : 0 ≤ sint.Z o.Limit' := ho.2.2.2.2.1
  have hL1 : sint.Z o.Limit' ≤ 1024 := ho.2.2.2.2.2.1
  -- the reply cut at the limit
  have htrunc : ∀ l' : List EtcdKv, txn.srvTrunc rw l' =
      l'.take (if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l'.length then (sint.Z o.Limit').toNat
        else l'.length) := by
    intro l'
    unfold txn.srvTrunc txn.srvMore
    rw [hw.limit]
    by_cases h : 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l'.length
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; exact (List.take_length).symm
  rcases effOrderL_cases o ho with ⟨h0, hT0, -⟩ | ⟨h12, -⟩
  · -- no sort: the reply is the model's key-values, cut
    have heff : rw.effSortOrder = W64 0 := by rw [hw.eff, h0]
    have hl : l = (mvcc.takeLimit (mvcc.limitOf (txn.rangeLimitOf rw)) R).map
        (txn.kvRead (txn.fastKeysOnly rw)) :=
      hsort.2.2.2 (by rw [heff]; decide) (by rw [heff]; decide)
    simp only [h0, ne_eq, not_true_eq_false, ite_false]
    have hlZ : l = (if 0 < sint.Z o.Limit' then
        (R.map (txn.kvRead (txn.fastKeysOnly rw))).take ((sint.Z o.Limit').toNat + 1)
        else R.map (txn.kvRead (txn.fastKeysOnly rw))) := by
      rw [hl, hw.lim, h0]
      by_cases hlp : 0 < sint.Z o.Limit'
      · have hlim : mvcc.limitOf (o.Limit' + W64 1) = some ((sint.Z o.Limit').toNat + 1) := by
          unfold mvcc.limitOf
          have : sint.Z (o.Limit' + W64 1) = sint.Z o.Limit' + 1 := by word
          rw [this, if_pos (by omega)]
          congr 1; omega
        simp only [true_and, hlp, ite_true, hlim, mvcc.takeLimit, List.map_take]
      · have hlim : mvcc.limitOf (W64 0) = none := by unfold mvcc.limitOf; simp
        simp only [hlp, and_false, ite_false, hlim, mvcc.takeLimit]
    have hgot : m.kvs.map kvOfE = (l.take (if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l.length then
        (sint.Z o.Limit').toNat else l.length)).map (fun v => kvOfE (txn.respKv rw v)) := by
      rw [hkvs, htrunc, List.map_map]; rfl
    have hm : m.more = decide (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l.length) := by
      rw [hmore]; unfold txn.srvMore; rw [hw.limit]
    rw [hlZ] at hgot hm
    obtain ⟨e1, e2⟩ := trunc_take (R.map (txn.kvRead (txn.fastKeysOnly rw)))
      (fun v => kvOfE (txn.respKv rw v)) (sint.Z o.Limit') hL0
    rw [e1] at hgot
    rw [e2] at hm
    have hA : (R.map (txn.kvRead (txn.fastKeysOnly rw))).map (fun v => kvOfE (txn.respKv rw v)) =
        X.map (bko o.KeysOnly') := by
      rw [List.map_map, ← hX, List.map_map]
      exact congrArg (fun f => R.map f) hfun
    rw [hA] at hgot hm
    rw [hgot, hm, hcount]
    have hAlen : (X.map (bko o.KeysOnly')).length = R.length := by rw [List.length_map, hXlen]
    rw [← hAlen]
    exact rangeMatch_take o _ _ _ _ (by rw [hAlen]; exact hRlen) rfl rfl rfl rfl (fun _ => rfl)
      (fun _ h => h) hXnd
  · -- sorted: the reply and the model's are sorted permutations of one list
    have hne : effOrderL o ≠ W64 0 := by rcases h12 with h | h <;> rw [h] <;> decide
    simp only [hne, ne_eq, not_false_eq_true, ite_true]
    rw [hw.lim] at hsort
    simp only [hne, false_and, ite_false] at hsort
    have hlim : mvcc.limitOf (W64 0) = none := by unfold mvcc.limitOf; simp
    rw [hlim] at hsort
    simp only [mvcc.takeLimit] at hsort
    have hgot : m.kvs.map kvOfE = (l.map (fun v => kvOfE (txn.respKv rw v))).take
        (if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l.length then (sint.Z o.Limit').toNat
         else l.length) := by
      rw [hkvs, htrunc, List.map_map, List.map_take]; rfl
    have hm : m.more = decide (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < l.length) := by
      rw [hmore]; unfold txn.srvMore; rw [hw.limit]
    rw [hgot, hm]
    generalize hord : effOrderL o = ord at h12 hne
    generalize hG : l.map (fun v => kvOfE (txn.respKv rw v)) = G
    -- the permutations
    have hGp : G.Perm (X.map (bko o.KeysOnly')) := by
      rw [← hG, ← hX, List.map_map]
      have := hsort.1.map (fun v => kvOfE (txn.respKv rw v))
      rw [List.map_map] at this
      have hc : (fun v => kvOfE (txn.respKv rw v)) ∘ txn.kvRead (txn.fastKeysOnly rw) =
          bko o.KeysOnly' ∘ kvOfE := hfun
      rw [hc] at this
      exact this
    have hAp : ((sortKVsL X o.Target' ord).map (bko o.KeysOnly')).Perm (X.map (bko o.KeysOnly')) :=
      (sortKVsL_perm _ _ _).map _
    -- sorted by the target values
    have hGs : G.Pairwise (fun a b => leO ord (tvK o.Target' a) (tvK o.Target' b)) := by
      rw [← hG]
      apply pairwise_tv l _ (fun v => tvK o.Target' (kvOfE v)) (rw.keysOnly = true ∧ o.Target' = W64 4)
        o.Target' ord (fun v => tvK_resp rw o.Target' v)
      have heff : rw.effSortOrder = ord := by rw [hw.eff, hord]
      rcases h12 with h | h
      · have h1 := hsort.2.1 (by rw [heff, h])
        rw [hw.target] at h1
        refine h1.imp (fun {a b} hab => ?_)
        unfold leO; rw [h, if_neg (by decide)]; exact (kvLeBy_iff _ _ _).1 hab
      · have h2 := hsort.2.2.1 (by rw [heff, h])
        rw [hw.target] at h2
        refine h2.imp (fun {a b} hab => ?_)
        unfold leO; rw [h, if_pos rfl]; exact (kvLeBy_iff _ _ _).1 hab
    have hAs : ((sortKVsL X o.Target' ord).map (bko o.KeysOnly')).Pairwise
        (fun a b => leO ord (tvK o.Target' a) (tvK o.Target' b)) := by
      apply pairwise_tv _ _ (tvK o.Target') (o.KeysOnly' = true ∧ o.Target' = W64 4) o.Target' ord
        (fun v => tvK_bko o.Target' o.KeysOnly' v)
      refine (sortKVsL_sorted o.Target' ord X).imp (fun {a b} hab => ?_)
      rw [Rk_iff] at hab
      unfold leO; exact hab
    generalize hA : (sortKVsL X o.Target' ord).map (bko o.KeysOnly') = A at hAp hAs
    have hGA : G.Perm A := hGp.trans hAp.symm
    have htv : G.map (tvK o.Target') = A.map (tvK o.Target') :=
      List.Perm.eq_of_pairwise (le := leO ord) (fun _ _ _ _ h1 h2 => leO_antisymm h1 h2)
        (List.pairwise_map.2 hGs) (List.pairwise_map.2 hAs) (hGA.map _)
    have hGnd : (G.map KV.Key').Nodup := (hXnd.perm (hGp.map _).symm)
    have hT : o.Target' = W64 0 → G = A := by
      intro hT0
      refine List.Perm.eq_of_pairwise (le := fun a b => leO ord (tvK o.Target' a) (tvK o.Target' b))
        (fun a b ha hb h1 h2 => ?_) hGs hAs hGA
      have := leO_antisymm h1 h2
      rw [hT0, tvK_zero, tvK_zero] at this
      exact eq_of_mem_key _ hXnd a (hGp.subset ha) b (hAp.subset hb) (Sum.inr.inj this)
    have hlG : l.length = R.length := by rw [hsort.1.length_eq, List.length_map]
    have hGlen : G.length = A.length := hGA.length_eq
    have hAlen : A.length = R.length := by rw [hAp.length_eq, List.length_map, hXlen]
    have hgoal := rangeMatch_take o G A (W64 (A.length : Int))
      (decide (0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < A.length))
      (by rw [hAlen]; exact hRlen) hGlen rfl rfl htv hT (fun x h => hGA.subset h) hGnd
    have hll : l.length = A.length := by rw [hlG, hAlen]
    rw [hcount, hll, ← hAlen]
    exact hgoal

/-! ## `callRange`'s output -/

/-- **`callRange`'s input**: a range of `key` (or `[key, e)`, or from `key` on) with the options `o`. -/
def rangeInM (key e : GoString) (o : ROpt) : InM :=
  { zIn with kind := W64 0, key := key, end_ := e, opt := o }

/-- `mrun` of a range input is `rangeInM`'s. -/
theorem mrunL_rangeInM_kind (x : InM) (st : GSt) (h : x.kind = W64 0) :
    mrunL x st = mrunL (rangeInM x.key x.end_ x.opt) st := by
  unfold mrunL rangeInM
  simp [h]

/-- **`callRange`'s output passes `outEqual` against the model's** at the state the server answered
at: its revision, and the reply's key-values, count and `More` (`range_refine`). -/
theorem range_out (σ : KVState) (key e : GoString) (o : ROpt) (hk : key ≠ []) (ho : optOkG o)
    (hlen : σ.kvs.length < 2 ^ 63) (m : RangeRespM)
    (hok : txn.srvRangeOk (rangeW key e o) σ.kvs m.kvs m.more)
    (hc : m.count = txn.srvCount (rangeW key e o) σ.kvs true)
    (hrev : m.hdr.revision = W64 (σ.rev : Int)) :
    outEqualL (rangeInM key e o) []
      { zOut with rev := m.hdr.revision, kvs := m.kvs.map kvOfE, count := m.count, more := m.more }
      (mrunL (rangeInM key e o) (gstOf σ)).2.1 = true := by
  have h := range_refine σ key e o hk ho hlen m hok hc
  unfold mrunL outEqualL
  simp only [rangeInM, zOut, ite_true, hrev, gstOf] at h ⊢
  simpa [gstOf] using h

theorem getModel_rev (k e : GoString) (o : ROpt) : (opGetModel k (rangeOptsM e o)).base.rev = W64 0 := by
  unfold rangeOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;>
    by_cases hl : 0 < sint.Z o.Limit' <;> cases hk : o.KeysOnly' <;>
    simp [hl, opFold, op_simps, withKeysOnlyM]

theorem getModel_ser (k e : GoString) (o : ROpt) :
    (opGetModel k (rangeOptsM e o)).base.serializable = false := by
  unfold rangeOptsM
  rcases endOptsM_cases e with h | h | h <;> rw [h] <;>
    by_cases hl : 0 < sint.Z o.Limit' <;> cases hk : o.KeysOnly' <;>
    simp [hl, opFold, op_simps, withKeysOnlyM]

/-- The request reads the current store. -/
theorem rangeW_reads (σ : KVState) (key e : GoString) (o : ROpt) :
    (σ.at (σ.readRev (opGetModel key (rangeOptsM e o)).base.rev)).kvs = σ.kvs := by
  rw [getModel_rev]
  unfold KVState.readRev
  simp
  rfl

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
