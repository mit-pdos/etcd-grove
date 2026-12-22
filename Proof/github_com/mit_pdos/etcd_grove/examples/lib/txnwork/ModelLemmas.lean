/-
Lean-first (no Rocq counterpart).

# txnwork: the Go model's pure form (kv scw, 2026-12-05)

`examples/lib/txnwork/txnwork.go`'s model (`Model()`'s `mrun`, over a store of `entry`s sorted by
key) as pure functions, one per Go function, computing what it computes (its spec,
`Spec/.../txnwork/<fn>.lean`, says the Go function returns the pure one's value):

- the records over lists: `NodeM`, `InM` (an `Input`: its slices as lists, its nested
  transactions `subs`), `TxM` (a `tx`: its place `idx` as an integer, `-1` the top), `TResM`,
  `OutM`, `WSetM`, and the store `GSt`; the Go structs without slices (`Cmp`, `ROpt`, `TOp`, `VR`,
  `KV`, `entry`) are used as they are;
- the store's helpers: `findL`, `lookupL`, `setKeyL`, `inRangeL`, `delRangeL`, `putL`, `putIgnL`,
  `holdsL`, `holdsAllL`; a range's: `effOrderL`, `tgtCmpL`, `sortKVsL` (`mergeL`), `rangeAllL`,
  `moreL`;
- the transaction's: `topTxL`, `nodeTxL`, `tooManyOpsL`, `unionL`, `coversL`, `branchOkL`,
  `ignOkL`, `runTxL`, `txWritesL`; `mrunL`, `mstepL`, `isWriteL`;
- the comparisons of answers: `rangeMatchL`, `resEqualL`, `outEqualL`;
- the orders of the records with lists (`cmpNodeO`, `cmpInO`, `cmpStO`; the others are
  `Order.lean`'s).

The functions recursive over nested transactions (`nodeTxL` refers only to a later node, or gives
the empty transaction) terminate by `txMeasure`/`brMeasure` (`msr_nodeTx`). A Go `int` index or
length is an `Int`/`Nat` here (a slice's length fits); a Go `int64`/`int` that the code adds or
subtracts with wrapping (revisions, counts, the budget) is a `w64`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Order
public import Perennial.Std.Word.Automation

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical
open Std

section go
variable [GooseExts]

/-! ## The records -/

/-- A nested transaction (`Node`). -/
structure NodeM where
  cmps : List Cmp
  thn : List TOp
  els : List TOp

/-- An operation (`Input`): its slices as lists. -/
structure InM where
  kind : w64
  key : GoString
  val : GoString
  end_ : GoString
  ign : w64
  opt : ROpt
  cmps : List Cmp
  thn : List TOp
  els : List TOp
  subs : List NodeM
  prev : Bool

/-- A transaction and its place (`tx`): `-1` the top, `i` the input's `subs[i]`. -/
structure TxM where
  cmps : List Cmp
  thn : List TOp
  els : List TOp
  idx : Int

/-- A transaction operation's result (`TRes`). -/
structure TResM where
  kind : w64
  n : w64
  ok : Bool
  kvs : List KV
  count : w64
  more : Bool

/-- An operation's result (`Output`). -/
structure OutM where
  err : Bool
  fail : w64
  rev : w64
  n : w64
  ok : Bool
  res : List TResM
  kvs : List KV
  count : w64
  more : Bool
  prev : List KV

/-- A branch's writes (`wset`). -/
structure WSetM where
  puts : List GoString
  delKeys : List GoString
  delEnds : List GoString

/-- A store (`store`): its entries, sorted by key, and its revision. -/
structure GSt where
  kvs : List entry
  rev : w64

/-- The zero `VR` (`VR{}`). -/
def zVR : VR := ⟨[], W64 0, W64 0, W64 0⟩

/-- The zero `TRes` of kind `k` (`TRes{Kind: k}`). -/
def zRes (k : w64) : TResM := ⟨k, W64 0, false, [], W64 0, false⟩

/-- The zero `TOp` (`TOp{}`). -/
def zTOp : TOp := ⟨W64 0, [], [], [], W64 0, ⟨W64 0, W64 0, W64 0, false⟩, W64 0⟩

/-- The zero `Output` (`Output{}`). -/
def zOut : OutM := ⟨false, W64 0, W64 0, W64 0, false, [], [], W64 0, false, []⟩

/-- The empty `wset`. -/
def zW : WSetM := ⟨[], [], []⟩

/-- `FromKey`, as a range end: every key from the range's key on. -/
def fromKeyS : GoString := [W8 0]

/-! ## The store -/

/-- `find(kvs, k)`: the place of `k` in the sorted `kvs`, the first entry not below it (the
binary search's result on a sorted list). -/
def findL (es : List entry) (k : GoString) : Nat :=
  (es.takeWhile (fun e => decide (go.GoStringLt e.key' k))).length

/-- `lookup(kvs, k)`: `k`'s value, if it is at its place. -/
def lookupL (es : List entry) (k : GoString) : VR × Bool :=
  match es[findL es k]? with
  | some e => if e.key' = k then (e.r', true) else (zVR, false)
  | none => (zVR, false)

/-- `setKey(kvs, k, r)`: `kvs` with `k`'s value `r` at its place. -/
def setKeyL (es : List entry) (k : GoString) (r : VR) : List entry :=
  let i := findL es k
  let j := if (es[i]?.map entry.key') = some k then i + 1 else i
  es.take i ++ ⟨k, r⟩ :: es.drop j

/-- `inRange(k, key, end)`: `k` itself if `end` is empty, from `key` on if `end` is `FromKey`,
else `[key, end)`. -/
def inRangeL (k key e : GoString) : Bool :=
  if e = [] then decide (k = key)
  else if e = fromKeyS then !decide (go.GoStringLt k key)
  else !decide (go.GoStringLt k key) && decide (go.GoStringLt k e)

/-- `delRange(kvs, key, end)`: `kvs` without the range's keys, and how many it removed. -/
def delRangeL (es : List entry) (key e : GoString) : List entry × w64 :=
  (es.filter (fun x => !inRangeL x.key' key e),
    W64 (es.filter (fun x => inRangeL x.key' key e)).length)

/-- `put(kvs, r, k, v)`: the key's version one more, its create revision kept (`r` if new). -/
def putL (es : List entry) (r : w64) (k v : GoString) : List entry :=
  let p := lookupL es k
  setKeyL es k ⟨v, r, if p.2 then p.1.Ver' + W64 1 else W64 1, if p.2 then p.1.Create' else r⟩

/-- `putIgn(kvs, r, k, v, ign)`: with `IgnValue` the key keeps its value. -/
def putIgnL (es : List entry) (r : w64) (k v : GoString) (ign : w64) : List entry :=
  if ign &&& W64 1 ≠ W64 0 then putL es r k (lookupL es k).1.Val' else putL es r k v

/-- `holdsVR(r, c)`: a comparison's verdict on a key's value `r` (etcd's `compareKV`; a lease is `0`,
the workload attaching none). -/
def holdsVRL (r : VR) (c : Cmp) : Bool :=
  let d : Ordering :=
    if c.Kind' = W64 0 then cmpS r.Val' c.Val'
    else if c.Kind' = W64 4 then cmpW (W64 0) c.Num'
    else if c.Kind' = W64 1 then cmpW r.Ver' c.Num'
    else if c.Kind' = W64 3 then cmpW r.Create' c.Num'
    else cmpW r.Mod' c.Num'
  if c.Result' = W64 1 then decide (d ≠ .eq)
  else if c.Result' = W64 2 then decide (d = .gt)
  else if c.Result' = W64 3 then decide (d = .lt)
  else decide (d = .eq)

/-- `holds(kvs, c)`: a comparison's verdict (etcd's `applyCompare`): it holds of every entry of its
range (`inRange` of `Key`, `End`); of none (no entry there), a value comparison fails, another
compares the zero `VR`. -/
def holdsL (es : List entry) (c : Cmp) : Bool :=
  let sel := es.filter (fun e => inRangeL e.key' c.Key' c.End')
  if sel = [] then Bool.and (!decide (c.Kind' = W64 0)) (holdsVRL zVR c)
  else sel.all (fun e => holdsVRL e.r' c)

/-- `holdsAll(kvs, cmps)`. -/
def holdsAllL (es : List entry) (cs : List Cmp) : Bool := cs.all (holdsL es)

/-! ## Ranges -/

/-- `effOrder(o)`. -/
def effOrderL (o : ROpt) : w64 :=
  if o.Target' = W64 0 then (if o.Order' = W64 2 then W64 2 else W64 0)
  else if o.Order' = W64 0 then W64 1 else o.Order'

/-- `tgtCmp(a, b, target)`. -/
def tgtCmpL (a b : KV) (target : w64) : Ordering :=
  if target = W64 1 then cmpW a.R'.Ver' b.R'.Ver'
  else if target = W64 2 then cmpW a.R'.Create' b.R'.Create'
  else if target = W64 3 then cmpW a.R'.Mod' b.R'.Mod'
  else if target = W64 4 then cmpS a.R'.Val' b.R'.Val'
  else cmpS a.Key' b.Key'

/-- `sortKVs`'s merge of `a` and `b`: `b`'s head first when it is below `a`'s by the target in
the order `ord` (descending: reversed). -/
def mergeL (target ord : w64) : List KV → List KV → List KV
  | [], ys => ys
  | xs, [] => xs
  | a :: xs, b :: ys =>
    let c := tgtCmpL b a target
    let c := if ord = W64 2 then c.swap else c
    if c = .lt then b :: mergeL target ord (a :: xs) ys else a :: mergeL target ord xs (b :: ys)
termination_by xs ys => xs.length + ys.length

/-- `sortKVs(kvs, target, ord)`: a merge sort, split at the middle. -/
def sortKVsL (kvs : List KV) (target ord : w64) : List KV :=
  if h : kvs.length ≤ 1 then kvs
  else
    mergeL target ord (sortKVsL (kvs.take (kvs.length / 2)) target ord)
      (sortKVsL (kvs.drop (kvs.length / 2)) target ord)
termination_by kvs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-- `rangeAll(kvs, key, end, o)`: the range's key-values sorted as etcd sorts them, without values
if keys-only, before the limit; and their count. -/
def rangeAllL (es : List entry) (key e : GoString) (o : ROpt) : List KV × w64 :=
  let out : List KV := (es.filter (fun x => inRangeL x.key' key e)).map fun x => ⟨x.key', x.r'⟩
  let ord := effOrderL o
  let out := if ord ≠ W64 0 then sortKVsL out o.Target' ord else out
  let out := if o.KeysOnly' then out.map (fun kv => ⟨kv.Key', { kv.R' with Val' := [] }⟩) else out
  (out, W64 out.length)

/-- `more(o, count)`: a limit below the count. -/
def moreL (o : ROpt) (count : w64) : Bool :=
  decide (0 < sint.Z o.Limit') && decide (sint.Z o.Limit' < sint.Z count)

/-! ## Transactions -/

/-- `topTx(in)`. -/
def topTxL (x : InM) : TxM := ⟨x.cmps, x.thn, x.els, -1⟩

/-- `nodeTx(in, from, sub)`: `subs[sub]` if `sub` is after `from`, else the empty transaction
(after every node). -/
def nodeTxL (x : InM) (fr sub : Int) : TxM :=
  if fr < sub ∧ sub < x.subs.length then
    let n := x.subs.getD sub.toNat ⟨[], [], []⟩
    ⟨n.cmps, n.thn, n.els, sub⟩
  else ⟨[], [], [], x.subs.length⟩

/-- The recursions' measure at place `i`, of a non-empty transaction or branch (`ne`). -/
def msr (x : InM) (i : Int) (ne : Bool) : Nat := (x.subs.length - i).toNat + (if ne then 1 else 0)

/-- A transaction's measure. -/
def txMeasure (x : InM) (t : TxM) : Nat := msr x t.idx (decide (t.thn ≠ [] ∨ t.els ≠ []))

theorem msr_nodeTx (x : InM) (fr s : Int) (b : Bool)
    (hb : b = true → (nodeTxL x fr s).thn ≠ [] ∨ (nodeTxL x fr s).els ≠ []) :
    msr x (nodeTxL x fr s).idx b < msr x fr true := by
  by_cases h : fr < s ∧ s < x.subs.length
  · simp only [nodeTxL, h, and_self, ↓reduceIte, msr]; split <;> omega
  · simp only [nodeTxL, h, ↓reduceIte, ne_eq, not_true_eq_false, or_self, imp_false,
      Bool.not_eq_true] at hb ⊢
    subst hb
    simp [msr]

theorem txMeasure_lt (x : InM) (t : TxM) (s : Int) (hne : t.thn ≠ [] ∨ t.els ≠ []) :
    txMeasure x (nodeTxL x t.idx s) < txMeasure x t := by
  have h := msr_nodeTx x t.idx s (decide ((nodeTxL x t.idx s).thn ≠ [] ∨ (nodeTxL x t.idx s).els ≠ []))
    (fun h => of_decide_eq_true h)
  simpa [txMeasure, hne] using h

theorem ne_of_mem_app {α : Type} {a : α} {l₁ l₂ : List α} (h : a ∈ l₁ ++ l₂) : l₁ ≠ [] ∨ l₂ ≠ [] := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (List.ne_nil_of_mem h)
  · exact Or.inr (List.ne_nil_of_mem h)

theorem ne_of_mem_ite {α : Type} {a : α} {c : Prop} [Decidable c] {l₁ l₂ : List α}
    (h : a ∈ (if c then l₁ else l₂)) : l₁ ≠ [] ∨ l₂ ≠ [] := by
  split at h
  · exact Or.inl (List.ne_nil_of_mem h)
  · exact Or.inr (List.ne_nil_of_mem h)

/-- `tooManyOps(in, t, budget)`: etcd's `checkTxnRequest` against `--max-txn-ops`: the most of a
transaction's comparisons and branches' operations above the budget, at any depth (a nested one
gets the budget less its parent's count). -/
def tooManyOpsL (x : InM) (t : TxM) (budget : w64) : Bool :=
  let opc : Nat := max (max t.cmps.length t.thn.length) t.els.length
  if sint.Z budget < opc then true
  else (t.thn ++ t.els).attach.any fun ⟨op, _⟩ =>
    decide (op.Kind' = W64 3) && tooManyOpsL x (nodeTxL x t.idx (sint.Z op.Sub')) (budget - W64 opc)
termination_by txMeasure x t
decreasing_by exact txMeasure_lt x t _ (ne_of_mem_app ‹_›)

/-- `hasKey`'s membership, as `unionL` adds `b`'s puts not yet in `a`'s. -/
def addNew (acc : List GoString) (p : GoString) : List GoString := if p ∈ acc then acc else acc ++ [p]

/-- `union(a, b)`. -/
def unionL (a b : WSetM) : WSetM :=
  ⟨b.puts.foldl addNew a.puts, a.delKeys ++ b.delKeys, a.delEnds ++ b.delEnds⟩

/-- `w.covers(k)`: put, or in a deleted range (`delKeys[i]`, `delEnds[i]`). -/
def coversL (w : WSetM) (k : GoString) : Bool :=
  Bool.or (decide (k ∈ w.puts)) ((w.delKeys.zip w.delEnds).any fun p => inRangeL k p.1 p.2)

/-- A branch's measure. -/
def brMeasure (x : InM) (fr : Int) (ops : List TOp) : Nat := msr x fr (decide (ops ≠ []))

theorem brMeasure_lt (x : InM) (fr s : Int) (ops : List TOp) (hne : ops ≠ [])
    (l : List TOp) (hl : l = (nodeTxL x fr s).thn ∨ l = (nodeTxL x fr s).els) :
    brMeasure x (nodeTxL x fr s).idx l < brMeasure x fr ops := by
  have h := msr_nodeTx x fr s (decide (l ≠ [])) (by
    intro h; have h := of_decide_eq_true h
    rcases hl with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h)
  simpa [brMeasure, hne] using h

/-- Whether two of a branch's items write a common key: a put of one covered by another
(`branchOk`'s loops). -/
def pairsBad (items : List WSetM) : Bool :=
  (List.range items.length).any fun i => (List.range items.length).any fun j =>
    decide (i ≠ j) && (items.getD i zW).puts.any (coversL (items.getD j zW))

/-- `branchOk(in, from, ops)`: etcd's rule against writing a key twice in a branch (a nested
transaction's two branches as one item); its writes. -/
def branchOkL (x : InM) (fr : Int) (ops : List TOp) : WSetM × Bool :=
  let items : Option (List WSetM) := ops.attach.foldl (fun acc ⟨op, _⟩ =>
    acc.bind fun items =>
      if op.Kind' = W64 1 then some (items ++ [⟨[op.Key'], [], []⟩])
      else if op.Kind' = W64 2 then some (items ++ [⟨[], [op.Key'], [op.End']⟩])
      else if op.Kind' = W64 3 then
        let t := nodeTxL x fr (sint.Z op.Sub')
        let rt := branchOkL x t.idx t.thn
        let re := branchOkL x t.idx t.els
        if rt.2 && re.2 then some (items ++ [unionL rt.1 re.1]) else none
      else some items) (some [])
  match items with
  | none => (zW, false)
  | some items => if pairsBad items then (zW, false) else (items.foldl unionL zW, true)
termination_by brMeasure x fr ops
decreasing_by
  all_goals first
    | exact brMeasure_lt x fr _ ops (List.ne_nil_of_mem ‹_›) _ (Or.inl rfl)
    | exact brMeasure_lt x fr _ ops (List.ne_nil_of_mem ‹_›) _ (Or.inr rfl)

/-- `ignOk(in, pre, t)`: every flagged put the transaction runs (in the branches its comparisons
choose on `pre`) is of a key in `pre`. -/
def ignOkL (x : InM) (pre : List entry) (t : TxM) : Bool :=
  (if holdsAllL pre t.cmps then t.thn else t.els).attach.all fun ⟨op, _⟩ =>
    Bool.and (Bool.or (!(decide (op.Kind' = W64 1) && decide (op.Ign' ≠ W64 0))) (lookupL pre op.Key').2)
      (Bool.or (!decide (op.Kind' = W64 3)) (ignOkL x pre (nodeTxL x t.idx (sint.Z op.Sub'))))
termination_by txMeasure x t
decreasing_by exact txMeasure_lt x t _ (ne_of_mem_ite ‹_›)

/-- `runTx`'s loop state: the store, the results, their operations, whether it changed. -/
abbrev RunAcc := List entry × List TResM × List TOp × Bool

/-- `runTx(in, pre, kvs, r, t)`: its comparisons on `pre`, the chosen branch's operations in order
on the store as it goes, every write at revision `r`; the store, the results and their operations
(a nested transaction's followed by its operations'), whether the store changed, the verdict. -/
def runTxL (x : InM) (pre kvs : List entry) (r : w64) (t : TxM) :
    List entry × List TResM × List TOp × Bool × Bool :=
  let ok := holdsAllL pre t.cmps
  let acc : RunAcc := (if ok then t.thn else t.els).attach.foldl (fun (acc : RunAcc) ⟨op, _⟩ =>
    let (kvs, res, rops, ch) := acc
    if op.Kind' = W64 1 then
      (putIgnL kvs r op.Key' op.Val' op.Ign', res ++ [zRes (W64 1)], rops ++ [op], true)
    else if op.Kind' = W64 2 then
      let d := delRangeL kvs op.Key' op.End'
      (d.1, res ++ [{ zRes (W64 2) with n := d.2 }], rops ++ [op], Bool.or ch (decide (0 < sint.Z d.2)))
    else if op.Kind' = W64 0 then
      let a := rangeAllL kvs op.Key' op.End' op.Opt'
      (kvs, res ++ [{ zRes (W64 0) with kvs := a.1, count := a.2, more := moreL op.Opt' a.2 }],
        rops ++ [op], ch)
    else if op.Kind' = W64 3 then
      let q := runTxL x pre kvs r (nodeTxL x t.idx (sint.Z op.Sub'))
      (q.1, res ++ { zRes (W64 3) with ok := q.2.2.2.2 } :: q.2.1, rops ++ op :: q.2.2.1,
        Bool.or ch q.2.2.2.1)
    else acc) (kvs, [], [], false)
  (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, ok)
termination_by txMeasure x t
decreasing_by exact txMeasure_lt x t _ (ne_of_mem_ite ‹_›)

/-- `prevOf(in, kvs, end)`: a put's (`end` empty) or a delete's previous key-values on the store
before it: with `in.Prev`, its key's or range's key-values in key order (`rangeAll` with no options);
none without. -/
def prevOfL (x : InM) (es : List entry) (e : GoString) : List KV :=
  if x.prev then (rangeAllL es x.key e ⟨W64 0, W64 0, W64 0, false⟩).1 else []

/-- `mrun(in, st)`: an operation's effect on the store, its output (a range's key-values before
the limit) and, for a transaction, the operations of its results; a transaction's refusals in
etcd's order (too many operations, a key written twice, a flagged put of a missing key). Any
kind but `KRange`, `KPut`, `KDel` is run as a transaction. -/
def mrunL (x : InM) (st : GSt) : GSt × OutM × List TOp :=
  if x.kind = W64 0 then
    let a := rangeAllL st.kvs x.key x.end_ x.opt
    (st, { zOut with rev := st.rev, kvs := a.1, count := a.2, more := moreL x.opt a.2 }, [])
  else if x.kind = W64 1 then
    if x.ign ≠ W64 0 ∧ (lookupL st.kvs x.key).2 = false then (st, { zOut with fail := W64 1 }, [])
    else
      let r := st.rev + W64 1
      (⟨putIgnL st.kvs r x.key x.val x.ign, r⟩, { zOut with rev := r, prev := prevOfL x st.kvs [] }, [])
  else if x.kind = W64 2 then
    let d := delRangeL st.kvs x.key x.end_
    if 0 < sint.Z d.2 then
      (⟨d.1, st.rev + W64 1⟩, { zOut with rev := st.rev + W64 1, n := d.2, prev := prevOfL x st.kvs x.end_ }, [])
    else (st, { zOut with rev := st.rev, n := W64 0 }, [])
  else
    let t := topTxL x
    if tooManyOpsL x t (W64 128) then (st, { zOut with fail := W64 3 }, [])
    else if Bool.or (!(branchOkL x t.idx t.thn).2) (!(branchOkL x t.idx t.els).2) then
      (st, { zOut with fail := W64 2 }, [])
    else if !ignOkL x st.kvs t then (st, { zOut with fail := W64 1 }, [])
    else
      let q := runTxL x st.kvs st.kvs (st.rev + W64 1) t
      let rev := if q.2.2.2.1 then st.rev + W64 1 else st.rev
      (⟨q.1, rev⟩, { zOut with rev := rev, ok := q.2.2.2.2, res := q.2.1 }, q.2.2.1)

/-- `mstep(in, st)`. -/
def mstepL (x : InM) (st : GSt) : GSt × OutM := ((mrunL x st).1, (mrunL x st).2.1)

/-- `txWrites(in, t)`: a put or a delete, at any depth. -/
def txWritesL (x : InM) (t : TxM) : Bool :=
  (t.thn ++ t.els).attach.any fun ⟨op, _⟩ =>
    Bool.or (Bool.or (decide (op.Kind' = W64 1)) (decide (op.Kind' = W64 2)))
      (decide (op.Kind' = W64 3) && txWritesL x (nodeTxL x t.idx (sint.Z op.Sub')))
termination_by txMeasure x t
decreasing_by exact txMeasure_lt x t _ (ne_of_mem_app ‹_›)

/-- `isWrite(in)`: a put, a delete, or a transaction with a write (only kind `KTxn`). -/
def isWriteL (x : InM) : Bool :=
  Bool.or (Bool.or (decide (x.kind = W64 1)) (decide (x.kind = W64 2)))
    (decide (x.kind = W64 3) && txWritesL x (topTxL x))

/-! ## The generator's one exclusion (`liveBugShape`) -/

/-- `sortNoneLimit(o)`: a target other than the key, no order, a limit. -/
def sortNoneLimitL (o : ROpt) : Bool :=
  decide (o.Order' = W64 0) && decide (o.Target' ≠ W64 0) && decide (0 < sint.Z o.Limit')

/-- `txHasRange(in, t, f)`: a range of the transaction, at any depth, with options `f` holds of. -/
def txHasRangeL (x : InM) (t : TxM) (f : ROpt → Bool) : Bool :=
  (t.thn ++ t.els).attach.any fun ⟨op, _⟩ =>
    Bool.or (decide (op.Kind' = W64 0) && f op.Opt')
      (decide (op.Kind' = W64 3) && txHasRangeL x (nodeTxL x t.idx (sint.Z op.Sub')) f)
termination_by txMeasure x t
decreasing_by exact txMeasure_lt x t _ (ne_of_mem_app ‹_›)

/-- `ks`'s keys appended in order, refused (`none`) at the first that `bad` rejects. -/
def addKeys (bad : List GoString → GoString → Bool) (ks : List GoString) (puts : List GoString) :
    Option (List GoString) :=
  ks.foldl (fun acc k => acc.bind fun ps => if bad ps k then none else some (ps ++ [k])) (some puts)

/-- `etcdIntervals(in, from, ops)`: etcd's `checkIntervals` at the pin on a branch (this level's
deletes first; each nested transaction's puts against the puts and deletes so far, its else-puts
may repeat its then-puts, then its deletes added; then this level's puts): the puts, the deletes
(so far, on a refusal), and whether it accepts. -/
def etcdIntervalsL (x : InM) (fr : Int) (ops : List TOp) : List GoString × WSetM × Bool :=
  let dl := ops.filter (fun op => decide (op.Kind' = W64 2))
  let dels0 : WSetM := ⟨[], dl.map TOp.Key', dl.map TOp.End'⟩
  let st : Sum WSetM (List GoString × WSetM) := ops.attach.foldl (fun acc ⟨op, _⟩ =>
    match acc with
    | .inl d => .inl d
    | .inr (puts, dels) =>
      if op.Kind' ≠ W64 3 then .inr (puts, dels)
      else
        let t := nodeTxL x fr (sint.Z op.Sub')
        let a := etcdIntervalsL x t.idx t.thn
        if !a.2.2 then .inl dels
        else
          let b := etcdIntervalsL x t.idx t.els
          if !b.2.2 then .inl dels
          else match addKeys (fun ps k => Bool.or (decide (k ∈ ps)) (coversL dels k)) a.1 puts with
            | none => .inl dels
            | some ps =>
              match addKeys (fun ps k => Bool.or (decide (k ∈ ps ∧ k ∉ a.1)) (coversL dels k)) b.1 ps with
              | none => .inl dels
              | some ps => .inr (ps, unionL (unionL dels ⟨[], a.2.1.delKeys, a.2.1.delEnds⟩)
                  ⟨[], b.2.1.delKeys, b.2.1.delEnds⟩)) (.inr ([], dels0))
  match st with
  | .inl d => ([], d, false)
  | .inr (puts, dels) =>
    match addKeys (fun ps k => Bool.or (decide (k ∈ ps)) (coversL dels k))
        ((ops.filter fun op => decide (op.Kind' = W64 1)).map TOp.Key') puts with
    | none => ([], dels, false)
    | some ps => (ps, dels, true)
termination_by brMeasure x fr ops
decreasing_by
  all_goals first
    | exact brMeasure_lt x fr _ ops (List.ne_nil_of_mem ‹_›) _ (Or.inl rfl)
    | exact brMeasure_lt x fr _ ops (List.ne_nil_of_mem ‹_›) _ (Or.inr rfl)

/-- `liveBugShape(in)`: an input that triggers a KV bug live at the etcd fork's pin, unless etcd
refuses it first for too many operations. -/
def liveBugShapeL (x : InM) : Bool :=
  if x.kind = W64 0 then sortNoneLimitL x.opt
  else if x.kind ≠ W64 3 then false
  else
    let t := topTxL x
    if tooManyOpsL x t (W64 128) then false
    else if t.thn.length + t.els.length = 0 then true
    else if txHasRangeL x t sortNoneLimitL then true
    else [t.thn, t.els].any fun ops => (etcdIntervalsL x t.idx ops).2.2 && !(branchOkL x t.idx ops).2

/-! ## The workload's names and the generator's inputs -/

/-- `keyName(i)`: `k` and `i`'s last four decimal digits (`k0000` to `k1023` for the workload). -/
def keyNameL (i : Nat) : GoString :=
  [W8 107, W8 (48 + (i / 1000 % 10 : Nat)), W8 (48 + (i / 100 % 10 : Nat)), W8 (48 + (i / 10 % 10 : Nat)),
    W8 (48 + (i % 10 : Nat))]

/-- `valName(i)`: `v` and the byte `'0' + i`. -/
def valNameL (i : Nat) : GoString := [W8 118, W8 (48 + (i : Int))]

/-- The workload's keys (`workloadKeys()`, `NKeys` of them). -/
def wksL : List GoString := (List.range 1024).map keyNameL

/-- The workload's values (`NVals` of them). -/
def valsL : List GoString := (List.range 8).map valNameL

/-- Entries sorted strictly by key (what `find`'s binary search needs). -/
def KeysSorted (es : List entry) : Prop := es.Pairwise (fun a b => go.GoStringLt a.key' b.key')

/-- Every nested-transaction reference of an input (its operations' and its nodes'). -/
def allRefs (x : InM) : List Int :=
  ((x.thn ++ x.els ++ x.subs.flatMap (fun n => n.thn ++ n.els)).filter
    (fun op => decide (op.Kind' = W64 3))).map fun op => sint.Z op.Sub'

/-- An input's size: its comparisons, operations and nodes, at every level. -/
def sizeIn (x : InM) : Nat :=
  x.cmps.length + x.thn.length + x.els.length +
    (x.subs.map fun n => 1 + n.cmps.length + n.thn.length + n.els.length).sum

/-- The keys an input puts, at every level. -/
def putKeys (x : InM) : List GoString :=
  (if x.kind = W64 1 then [x.key] else []) ++
    ((x.thn ++ x.els ++ x.subs.flatMap (fun n => n.thn ++ n.els)).filter
      (fun op => decide (op.Kind' = W64 1))).map TOp.Key'

/-- **An input of the workload's size**: no node referenced twice (so that a transaction's run
visits each node at most once: shared nodes would make its results exponential), at most `2^32`
comparisons, operations and nodes, its puts of workload keys (so that the store stays at most
`NKeys` entries). What every input `Gen` returns has; the model's specs take it. -/
def WorkIn (x : InM) : Prop := (allRefs x).Nodup ∧ sizeIn x < 2 ^ 32 ∧ ∀ k ∈ putKeys x, k ∈ wksL

/-- A range end `Gen` draws: the key alone, from the key on, or a workload key. -/
def endOkG (e : GoString) : Prop := e = [] ∨ e = fromKeyS ∨ e ∈ wksL

/-- A range's options `Gen` draws (`gen.opt`: not the excluded `sortNoneLimit`). -/
def optOkG (o : ROpt) : Prop :=
  0 ≤ sint.Z o.Target' ∧ sint.Z o.Target' < 5 ∧ 0 ≤ sint.Z o.Order' ∧ sint.Z o.Order' < 3 ∧
    0 ≤ sint.Z o.Limit' ∧ sint.Z o.Limit' ≤ 1024 ∧ sortNoneLimitL o = false

/-- A put's flags and value `Gen` draws (`gen.ign`: no value with `IgnValue`). -/
def ignValOkG (ign : w64) (v : GoString) : Prop :=
  0 ≤ sint.Z ign ∧ sint.Z ign < 4 ∧ (if ign &&& W64 1 ≠ W64 0 then v = [] else v ∈ valsL)

/-- A comparison `Gen` draws (`gen.cmp`). -/
def cmpOkG (c : Cmp) : Prop :=
  0 ≤ sint.Z c.Kind' ∧ sint.Z c.Kind' < 5 ∧ 0 ≤ sint.Z c.Result' ∧ sint.Z c.Result' < 4 ∧
    c.Key' ∈ wksL ∧ c.Val' ∈ valsL ∧ 0 ≤ sint.Z c.Num' ∧ sint.Z c.Num' ≤ 64 ∧ endOkG c.End'

/-- A transaction operation `Gen` draws (`gen.op`; a nested transaction's own operations are
checked as its node's). -/
def opOkG (op : TOp) : Prop :=
  0 ≤ sint.Z op.Kind' ∧ sint.Z op.Kind' < 4 ∧
    (op.Kind' = W64 0 → op.Key' ∈ wksL ∧ endOkG op.End' ∧ optOkG op.Opt') ∧
    (op.Kind' = W64 1 → op.Key' ∈ wksL ∧ ignValOkG op.Ign' op.Val') ∧
    (op.Kind' = W64 2 → op.Key' ∈ wksL ∧ endOkG op.End')

/-- **An input `genAny` may return**: the shapes it draws (a transaction: at most `MaxTxnOps`
comparisons and operations per branch, at least one operation, its nested transactions' at most
`MaxNested` in all, never refused for too many operations). -/
def GenShape (x : InM) : Prop :=
  0 ≤ sint.Z x.kind ∧ sint.Z x.kind < 4 ∧
    (x.kind = W64 0 → x.key ∈ wksL ∧ endOkG x.end_ ∧ optOkG x.opt) ∧
    (x.kind = W64 1 → x.key ∈ wksL ∧ ignValOkG x.ign x.val) ∧
    (x.kind = W64 2 → x.key ∈ wksL ∧ endOkG x.end_) ∧
    WorkIn x ∧
    (x.kind = W64 3 → x.cmps.length ≤ 128 ∧ x.thn.length ≤ 128 ∧ x.els.length ≤ 128 ∧
      x.thn ++ x.els ≠ [] ∧
      (∀ c ∈ x.cmps ++ x.subs.flatMap NodeM.cmps, cmpOkG c) ∧
      (∀ op ∈ x.thn ++ x.els ++ x.subs.flatMap (fun n => n.thn ++ n.els), opOkG op) ∧
      (x.subs.map fun n => n.cmps.length + n.thn.length + n.els.length).sum ≤ 1024 ∧
      tooManyOpsL x (topTxL x) (W64 128) = false)

/-- **An input `Gen` may return** (`genFrom`: `genAny`'s, not an excluded shape). -/
def GenIn (x : InM) : Prop := GenShape x ∧ liveBugShapeL x = false

/-! ## Answers -/

/-- `rangeMatch(o, got, gc, gm, all, mc, mm)`: the same count and more, the first `Limit` of the
model's key-values in number, each with the model's sort-target value at its place; by key, the
model's key-value itself, else one of the range's, with distinct keys. -/
def rangeMatchL (o : ROpt) (got : List KV) (gc : w64) (gm : Bool) (all : List KV) (mc : w64)
    (mm : Bool) : Bool :=
  let n : Nat := if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < all.length then (sint.Z o.Limit').toNat
    else all.length
  decide (gc = mc ∧ gm = mm ∧ got.length = n ∧
    ∀ i < got.length, tgtCmpL (got.getD i ⟨[], zVR⟩) (all.getD i ⟨[], zVR⟩) o.Target' = .eq ∧
      (if o.Target' = W64 0 then got.getD i ⟨[], zVR⟩ = all.getD i ⟨[], zVR⟩
       else got.getD i ⟨[], zVR⟩ ∈ all ∧
         ∀ j < i, (got.getD j ⟨[], zVR⟩).Key' ≠ (got.getD i ⟨[], zVR⟩).Key'))

/-- `resEqual(op, x, y)`: only the fields its kind answers. -/
def resEqualL (op : TOp) (a b : TResM) : Bool :=
  if a.kind ≠ b.kind then false
  else if a.kind = W64 2 then decide (a.n = b.n)
  else if a.kind = W64 0 then rangeMatchL op.Opt' a.kvs a.count a.more b.kvs b.count b.more
  else if a.kind = W64 3 then decide (a.ok = b.ok)
  else true

/-- `kvsEqual(a, b)`: the same key-values, in order. -/
def kvsEqualL (a b : List KV) : Bool := decide (a = b)

/-- `outEqual(in, ops, a, b)`: an output against the model's, only the fields the input's kind
answers; `ops` the operations of the model's transaction results. -/
def outEqualL (x : InM) (ops : List TOp) (a b : OutM) : Bool :=
  if a.err ∨ b.err ∨ a.fail ≠ b.fail then false
  else if a.fail ≠ W64 0 then true
  else if a.rev ≠ b.rev then false
  else if x.kind = W64 0 then rangeMatchL x.opt a.kvs a.count a.more b.kvs b.count b.more
  else if x.kind = W64 1 then kvsEqualL a.prev b.prev
  else if x.kind = W64 2 then decide (a.n = b.n) && kvsEqualL a.prev b.prev
  else decide (a.ok = b.ok ∧ a.res.length = b.res.length ∧ ops.length = b.res.length ∧
    ∀ i < a.res.length, resEqualL (ops.getD i zTOp) (a.res.getD i (zRes (W64 0)))
      (b.res.getD i (zRes (W64 0))) = true)

/-! ## The records' orders (`cmpNode`, `cmpInput`, `cmpStore`) -/

/-- `cmpNode`'s order. -/
def cmpNodeO : NodeM → NodeM → Ordering :=
  compareLex (cmpOn NodeM.cmps (cmpLenLex cmpCmpO)) (compareLex (cmpOn NodeM.thn (cmpLenLex cmpTOpO))
    (cmpOn NodeM.els (cmpLenLex cmpTOpO)))

instance : TransCmp cmpNodeO := by unfold cmpNodeO; infer_instance

instance : LawfulEqCmp cmpNodeO where
  compare_self {a} := ReflCmp.compare_self (cmp := cmpNodeO)
  eq_of_compare {a b} h := by
    simp only [cmpNodeO, compareLex_eq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    cases a; cases b
    simp only [NodeM.mk.injEq]
    exact ⟨cmpOn_eq h1, cmpOn_eq h2, cmpOn_eq h3⟩

/-- `cmpInput`'s order: field by field, slices by length then element by element. -/
def cmpInO : InM → InM → Ordering :=
  compareLex (cmpOn InM.kind cmpW) (compareLex (cmpOn InM.key cmpS)
    (compareLex (cmpOn InM.val cmpS) (compareLex (cmpOn InM.end_ cmpS)
    (compareLex (cmpOn InM.ign cmpW) (compareLex (cmpOn InM.opt cmpROptO)
    (compareLex (cmpOn InM.cmps (cmpLenLex cmpCmpO)) (compareLex (cmpOn InM.thn (cmpLenLex cmpTOpO))
    (compareLex (cmpOn InM.els (cmpLenLex cmpTOpO)) (compareLex (cmpOn InM.subs (cmpLenLex cmpNodeO))
    (cmpOn InM.prev cmpB))))))))))

instance : TransCmp cmpInO := by unfold cmpInO; infer_instance

instance : LawfulEqCmp cmpInO where
  compare_self {a} := ReflCmp.compare_self (cmp := cmpInO)
  eq_of_compare {a b} h := by
    simp only [cmpInO, compareLex_eq_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    cases a; cases b
    simp only [InM.mk.injEq]
    exact ⟨cmpOn_eq h1, cmpOn_eq h2, cmpOn_eq h3, cmpOn_eq h4, cmpOn_eq h5, cmpOn_eq h6,
      cmpOn_eq h7, cmpOn_eq h8, cmpOn_eq h9, cmpOn_eq h10, cmpOn_eq h11⟩

/-- `cmpStore`'s order: the revision, then the entries. -/
def cmpStO : GSt → GSt → Ordering :=
  compareLex (cmpOn GSt.rev cmpW) (cmpOn GSt.kvs (cmpLenLex cmpEntO))

instance : TransCmp cmpStO := by unfold cmpStO; infer_instance

instance : LawfulEqCmp cmpStO where
  compare_self {a} := ReflCmp.compare_self (cmp := cmpStO)
  eq_of_compare {a b} h := by
    simp only [cmpStO, compareLex_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases a; cases b
    simp only [GSt.mk.injEq]
    exact ⟨cmpOn_eq h2, cmpOn_eq h1⟩

end go

end etcd_txnlin
end EtcdGrove
end Perennial
