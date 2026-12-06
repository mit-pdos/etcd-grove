/-
The vocabulary of the `clientv3` functions translated for etcd's cache
(`client/v3/op.go`): the `Op` getters' model, `GetPrefixRangeEnd`, and how a `Get`'s `Op` is
built from its options (`OpGet`, `NewOp`, `applyOpts`, `IsOptsWithPrefix`/`FromKey`, the
`With*` options). Lean-first (no Rocq counterpart).

**`Op` models.** `OpModel` is what the cache reads of an `Op` through its getters and `opAt op o`
relates them (moved from `InvCache.lean`). `OpFull` adds the fields an option can change and
etcd's `KV.Get` reads that the getters do not (the operation type `t`, the key, `keysOnly`, and
the two flags `OpGet`'s check reads, and the lease `OpWatch`'s check reads), so that `OpFull` covers every field `Op.toRangeRequest`
sends: `key`, `end`, `rev`, `limit`, `sort` (only whether it is set: the client's statement
in `InvEtcd.lean` asks for none), `serializable`, `keysOnly`, `countOnly` and the four
revision filters. `opFullAt op o` adds them to `opAt` (the key, like the range end, read-only).

**Options.** An `OpOption` is a closure on `*Op`; `optSpec f g` says the closure `f` changes an
`Op` modelled by `o` into one modelled by `g o` (persistent, like `keyPredSpec`), and `optsAt sl
gs` that the read-only slice `sl` holds closures with the transformers `gs`, in order.
`OpGet(key, opts...)` applies them to `Op{t: tRange, key: []byte(key)}` (`opGetModel`), after
checking (by applying them to `NewOp()` twice) that not both `WithPrefix` and `WithFromKey`
were given, which panics (`opGetPanics`). The models of the `With*` options: `withLimitM`,
`withRevM`, `withPrefixM`, `withRangeM`, `withFromKeyM`, `withSerializableM`,
`withCountOnlyM`, and of the watch options `withProgressNotifyM`, `withCreatedNotifyM`.
`OpWatch(key, opts...)` applies them to the same start (`opWatchModel`) and panics if the
result asks for something a watch cannot do (`OpFull.watchPanics`, `opWatchPanics`).

**Puts and deletes** (for `client/v3/concurrency`'s transactions, `InvEtcdTxn.lean`): `OpFull`
also covers what `toRequestOp` sends of them: the value `val`, the sort option's target and
order (`opSortAt`: the `*SortOption`, read-only), `ignoreValue`/`ignoreLease`, and whether
`end` may be non-nil (`rangeEndSet`: `OpPut` panics on a non-nil `end`, which the contents
`rangeEnd` cannot tell). `OpPut(key, val, opts...)` (`opPutModel`, `putPanics`) and
`OpDelete(key, opts...)` (`opDeleteModel`, `opDeletePanics`) apply the options to their starts;
the new options are `withLeaseM`, `withMaxCreateRevM`, `withSortM` and `withTopM`
(`WithFirstCreate`, `WithLastCreate`).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.client.v3.OpSimpAttr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.cache.v3

/-! ## `GetPrefixRangeEnd` -/

/-- `clientv3.GetPrefixRangeEnd(prefix)` (`getPrefix`): drop the trailing `0xff` bytes and
increment the last remaining one; `[0]` ("from key") if every byte is `0xff` (or there is
none). -/
def prefixRangeEnd (p : GoString) : GoString :=
  match p.reverse.dropWhile (fun b => b == W8 255) with
  | [] => [W8 0]
  | b :: r => r.reverse ++ [b + W8 1]

/-- `getPrefix`'s loop finds a byte below `0xff` at `i`, with only `0xff` after it. -/
theorem prefixRangeEnd_of_lt (p : GoString) (i : Nat) (b : w8) (hi : p[i]? = some b)
    (hb : b ≠ W8 255) (hafter : ∀ j, i < j → ∀ x, p[j]? = some x → x = W8 255) :
    prefixRangeEnd p = p.take i ++ [b + W8 1] := by
  have hlen : i < p.length := by
    rcases Nat.lt_or_ge i p.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hi; cases hi
  have hsplit : p = p.take i ++ b :: p.drop (i + 1) := by
    have := List.take_append_drop i p
    rw [List.drop_eq_getElem_cons hlen] at this
    rw [List.getElem?_eq_getElem hlen] at hi
    cases hi
    exact this.symm
  have hff : ∀ x ∈ p.drop (i + 1), x = W8 255 := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    apply hafter (i + 1 + k) (by omega) x
    rw [List.getElem_drop] at hkx
    rw [List.getElem?_eq_getElem (by simp at hk; omega), hkx]
  unfold prefixRangeEnd
  conv => lhs; rw [hsplit]
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    List.dropWhile_append_of_pos (by
      intro x hx
      rw [List.mem_reverse] at hx
      simp [hff x hx])]
  rw [List.dropWhile_cons_of_neg (by simpa using hb)]
  simp

/-- `getPrefix`'s loop finds only `0xff` bytes. -/
theorem prefixRangeEnd_of_all (p : GoString) (hall : ∀ x ∈ p, x = W8 255) :
    prefixRangeEnd p = [W8 0] := by
  have hnil : ∀ l : List w8, (∀ x ∈ l, x = W8 255) →
      l.dropWhile (fun b => b == W8 255) = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.dropWhile_cons_of_pos (by simp [hl x (List.mem_cons_self ..)])]
      exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
  unfold prefixRangeEnd
  rw [hnil _ (fun x hx => hall x (List.mem_reverse.1 hx))]

/-! ## `clientv3.Op`: what the cache reads -/

/-- What the cache reads of a `clientv3.Op` (through its getters). -/
structure OpModel where
  countOnly : Bool
  prevKV : Bool
  /-- `sort != nil` -/
  sortSet : Bool
  limit : w64
  minModRev : w64
  maxModRev : w64
  minCreateRev : w64
  maxCreateRev : w64
  fragment : Bool
  createdNotify : Bool
  filterPut : Bool
  filterDelete : Bool
  /-- the contents of the range end `end` (`RangeBytes()`) -/
  rangeEnd : GoString
  rev : w64
  serializable : Bool
  progressNotify : Bool

/-- `validateGet`'s unsupported options. -/
def OpModel.getUnsupported (o : OpModel) : Bool :=
  decide (o.countOnly = true ∨ o.prevKV = true ∨ o.sortSet = true ∨ o.limit ≠ W64 0 ∨
    o.minModRev ≠ W64 0 ∨ o.maxModRev ≠ W64 0 ∨ o.minCreateRev ≠ W64 0 ∨
    o.maxCreateRev ≠ W64 0)

/-- `validateWatch`'s unsupported options. -/
def OpModel.watchUnsupported (o : OpModel) : Bool :=
  decide (o.prevKV = true ∨ o.fragment = true ∨ o.createdNotify = true ∨ o.filterPut = true ∨
    o.filterDelete = true)

/-- The pure part of `opAt`: the scalar fields. -/
def OpFields [GooseExts] (op : go_etcd_io.etcd.client.v3.Op) (o : OpModel) : Prop :=
  op.countOnly' = o.countOnly ∧ op.prevKV' = o.prevKV ∧ (op.sort' ≠ null ↔ o.sortSet = true) ∧
  op.limit' = o.limit ∧ op.minModRev' = o.minModRev ∧ op.maxModRev' = o.maxModRev ∧
  op.minCreateRev' = o.minCreateRev ∧ op.maxCreateRev' = o.maxCreateRev ∧
  op.fragment' = o.fragment ∧ op.createdNotify' = o.createdNotify ∧
  op.filterPut' = o.filterPut ∧ op.filterDelete' = o.filterDelete ∧ op.rev' = o.rev ∧
  op.serializable' = o.serializable ∧ op.progressNotify' = o.progressNotify

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The `Op` value `op` is modelled by `o`; its range end is a read-only byte slice. -/
def opAt (op : go_etcd_io.etcd.client.v3.Op) (o : OpModel) : IProp GF :=
  iprop(⌜OpFields op o⌝ ∗ op.end' ↦*□ o.rangeEnd)

instance opAt_persistent (op : go_etcd_io.etcd.client.v3.Op) (o : OpModel) :
    Persistent (opAt (GF := GF) op o) := by
  unfold opAt; infer_instance

end defs


/-! ## `clientv3.Op`: what a `Get` sends -/

/-- An `Op` as etcd's `KV.Get` reads it (`Op.toRangeRequest`), and as the options change it:
the getters' `OpModel`, the operation type, the key, `keysOnly`, `OpGet`'s two flags, and the
lease (`OpWatch` panics on one). -/
structure OpFull where
  base : OpModel
  /-- `t` (`opType`: `tRange` is `1`) -/
  t : w64
  /-- the contents of `key` -/
  key : GoString
  keysOnly : Bool
  /-- `isOptsWithPrefix` -/
  withPrefix : Bool
  /-- `isOptsWithFromKey` -/
  withFromKey : Bool
  /-- `leaseID` (`WithLease`) -/
  leaseID : w64
  /-- the contents of `val` (a put's value) -/
  val : GoString
  /-- `end != nil` may hold (an option set the range end); `false` means `end` is nil
  (`OpPut` panics on a non-nil `end`, which the contents `rangeEnd` cannot tell) -/
  rangeEndSet : Bool
  /-- `sort.Target`, `sort.Order` (meaningful when `base.sortSet`) -/
  sortTarget : w64
  sortOrder : w64
  ignoreValue : Bool
  ignoreLease : Bool

/-- The zero `OpModel` (a zero `Op`). -/
def OpModel.zero : OpModel :=
  { countOnly := false, prevKV := false, sortSet := false, limit := W64 0,
    minModRev := W64 0, maxModRev := W64 0, minCreateRev := W64 0, maxCreateRev := W64 0,
    fragment := false, createdNotify := false, filterPut := false, filterDelete := false,
    rangeEnd := [], rev := W64 0, serializable := false, progressNotify := false }

/-- `NewOp()`: `&Op{key: []byte("")}`. -/
def OpFull.newOp : OpFull :=
  { base := .zero, t := W64 0, key := [], keysOnly := false, withPrefix := false,
    withFromKey := false, leaseID := W64 0, val := [], rangeEndSet := false,
    sortTarget := W64 0, sortOrder := W64 0, ignoreValue := false, ignoreLease := false }

/-- What `OpGet(key, ...)` starts from: `Op{t: tRange, key: []byte(key)}`. -/
def OpFull.getInit (key : GoString) : OpFull := { OpFull.newOp with t := W64 1, key := key }

/-- The options' transformers applied in order (`applyOpts`). -/
def opFold (gs : List (OpFull → OpFull)) (o : OpFull) : OpFull := gs.foldl (fun o g => g o) o

/-- The `Op` `OpGet(key, opts...)` returns, for options with transformers `gs`. -/
def opGetModel (key : GoString) (gs : List (OpFull → OpFull)) : OpFull :=
  opFold gs (OpFull.getInit key)

/-- `OpGet` panics: the options set both `WithPrefix` and `WithFromKey` (`IsOptsWithPrefix`,
`IsOptsWithFromKey`, which apply them to `NewOp()`). -/
def opGetPanics (gs : List (OpFull → OpFull)) : Prop :=
  (opFold gs .newOp).withPrefix = true ∧ (opFold gs .newOp).withFromKey = true

/-- The `Op` `OpWatch(key, opts...)` returns, for options with transformers `gs`: the same as
`OpGet`'s (`Op{t: tRange, key: []byte(key)}` with the options applied). -/
def opWatchModel (key : GoString) (gs : List (OpFull → OpFull)) : OpFull :=
  opFold gs (OpFull.getInit key)

/-- `OpWatch`'s `switch`: the `Op` has a lease, a limit, a sort order, is serializable or
count-only, or has a revision filter. -/
def OpFull.watchPanics (o : OpFull) : Prop :=
  o.leaseID ≠ W64 0 ∨ o.base.limit ≠ W64 0 ∨ o.base.sortSet = true ∨
    o.base.serializable = true ∨ o.base.countOnly = true ∨
    o.base.minModRev ≠ W64 0 ∨ o.base.maxModRev ≠ W64 0 ∨
    o.base.minCreateRev ≠ W64 0 ∨ o.base.maxCreateRev ≠ W64 0

/-- `OpWatch(key, opts...)` panics: the options (applied to its start) set one of the fields
its `switch` rules out. -/
def opWatchPanics (key : GoString) (gs : List (OpFull → OpFull)) : Prop :=
  (opWatchModel key gs).watchPanics

/-- **The range a watch of `o` is of** (G2, 2026-10-30, the user's decision): `o` with an empty
key read as `"\x00"`, as etcd's server reads a create's key (`v3rpc/watch.go:266-269`, the
registered range's `createRangeOk`); the range from `""` would also contain the empty key, which
the server never watches. A non-empty key is kept (`OpFull.watchNorm_of_ne`). -/
def OpFull.watchNorm (o : OpFull) : OpFull :=
  if o.key = [] then { o with key := [W8 0] } else o

/-- A watch of a non-empty key is of its own range. -/
theorem OpFull.watchNorm_of_ne (o : OpFull) (h : o.key ≠ []) : o.watchNorm = o := by
  unfold OpFull.watchNorm; rw [if_neg h]

/-- The normalized key: `"\x00"` for an empty one. -/
theorem OpFull.watchNorm_key (o : OpFull) :
    o.watchNorm.key = (if o.key = [] then [W8 0] else o.key) := by
  unfold OpFull.watchNorm; split <;> rfl

/-- The normalized key is never empty. -/
theorem OpFull.watchNorm_key_ne (o : OpFull) : o.watchNorm.key ≠ [] := by
  rw [OpFull.watchNorm_key]; split
  · simp
  · assumption

/-- The normalization keeps everything but the key. -/
theorem OpFull.watchNorm_base (o : OpFull) : o.watchNorm.base = o.base := by
  unfold OpFull.watchNorm; split <;> rfl

theorem OpFull.watchNorm_t (o : OpFull) : o.watchNorm.t = o.t := by
  unfold OpFull.watchNorm; split <;> rfl

theorem OpFull.watchNorm_leaseID (o : OpFull) : o.watchNorm.leaseID = o.leaseID := by
  unfold OpFull.watchNorm; split <;> rfl

theorem OpFull.watchNorm_watchPanics (o : OpFull) : o.watchNorm.watchPanics ↔ o.watchPanics := by
  unfold OpFull.watchPanics; rw [OpFull.watchNorm_base, OpFull.watchNorm_leaseID]

/-- `WithLimit(n)` -/
def withLimitM (n : w64) (o : OpFull) : OpFull := { o with base := { o.base with limit := n } }
/-- `WithRev(rev)` -/
def withRevM (rev : w64) (o : OpFull) : OpFull := { o with base := { o.base with rev := rev } }
/-- `WithSerializable()` -/
def withSerializableM (o : OpFull) : OpFull :=
  { o with base := { o.base with serializable := true } }
/-- `WithCountOnly()` -/
def withCountOnlyM (o : OpFull) : OpFull := { o with base := { o.base with countOnly := true } }
/-- `WithProgressNotify()` -/
def withProgressNotifyM (o : OpFull) : OpFull :=
  { o with base := { o.base with progressNotify := true } }
/-- `WithCreatedNotify()` -/
def withCreatedNotifyM (o : OpFull) : OpFull :=
  { o with base := { o.base with createdNotify := true } }
/-- `WithRange(endKey)` -/
def withRangeM (endKey : GoString) (o : OpFull) : OpFull :=
  { o with base := { o.base with rangeEnd := endKey }, rangeEndSet := true }
/-- `WithFromKey()`: from `key` on (`"\x00"` for an empty key). -/
def withFromKeyM (o : OpFull) : OpFull :=
  { o with key := (if o.key = [] then [W8 0] else o.key),
           base := { o.base with rangeEnd := [W8 0] }, withFromKey := true, rangeEndSet := true }
/-- `WithPrefix()`: the keys with prefix `key` (every key, from `"\x00"`, for an empty key). -/
def withPrefixM (o : OpFull) : OpFull :=
  if o.key = [] then
    { o with key := [W8 0], base := { o.base with rangeEnd := [W8 0] }, withPrefix := true,
             rangeEndSet := true }
  else { o with base := { o.base with rangeEnd := prefixRangeEnd o.key }, withPrefix := true,
                rangeEndSet := true }
/-- `WithLease(id)` -/
def withLeaseM (id : w64) (o : OpFull) : OpFull := { o with leaseID := id }
/-- `WithMaxCreateRev(rev)` -/
def withMaxCreateRevM (rev : w64) (o : OpFull) : OpFull :=
  { o with base := { o.base with maxCreateRev := rev } }
/-- `WithMaxModRev(rev)` -/
def withMaxModRevM (rev : w64) (o : OpFull) : OpFull :=
  { o with base := { o.base with maxModRev := rev } }
/-- `WithMinModRev(rev)` -/
def withMinModRevM (rev : w64) (o : OpFull) : OpFull :=
  { o with base := { o.base with minModRev := rev } }
/-- `WithSort(target, order)`: a sort by key in ascending order is no sort (`SortNone`), since
etcd returns keys in that order anyway. -/
def withSortM (target order : w64) (o : OpFull) : OpFull :=
  { o with base := { o.base with sortSet := true }, sortTarget := target,
           sortOrder := (if target = W64 0 ∧ order = W64 1 then W64 0 else order) }
/-- `withTop(target, order)` (`WithFirstCreate()`, `WithLastCreate()`, ...): the options
`WithPrefix(), WithSort(target, order), WithLimit(1)`. -/
def withTopM (target order : w64) : List (OpFull → OpFull) :=
  [withPrefixM, withSortM target order, withLimitM (W64 1)]

/-- `WithKeysOnly()` -/
def withKeysOnlyM (o : OpFull) : OpFull := { o with keysOnly := true }
/-- `WithIgnoreLease()` -/
def withIgnoreLeaseM (o : OpFull) : OpFull := { o with ignoreLease := true }
/-- `WithIgnoreValue()` -/
def withIgnoreValueM (o : OpFull) : OpFull := { o with ignoreValue := true }
/-- `OpTxn(cmps, thenOps, elseOps)`'s `Op` (`Op{t: tTxn, cmps, thenOps, elseOps}`): no key, no
value, no option (the lists are `OpT`'s, `InvEtcdTxnOwn.lean`). -/
def OpFull.txnInit : OpFull := { OpFull.newOp with t := W64 4 }

/-! ### `OpPut`, `OpDelete` -/

/-- What `OpPut(key, val, ...)` starts from: `Op{t: tPut, key: []byte(key), val: []byte(val)}`. -/
def OpFull.putInit (key val : GoString) : OpFull :=
  { OpFull.newOp with t := W64 2, key := key, val := val }

/-- The `Op` `OpPut(key, val, opts...)` returns, for options with transformers `gs`. -/
def opPutModel (key val : GoString) (gs : List (OpFull → OpFull)) : OpFull :=
  opFold gs (OpFull.putInit key val)

/-- `OpPut`'s `switch` may panic: an option set a range end (`rangeEndSet`: conservative, since
the model keeps the contents of `end`, not whether it is nil), a limit, a revision, a sort, made
it serializable or count-only, set a revision filter, an event filter or `createdNotify`. -/
def OpFull.putPanics (o : OpFull) : Prop :=
  o.rangeEndSet = true ∨ o.base.limit ≠ W64 0 ∨ o.base.rev ≠ W64 0 ∨ o.base.sortSet = true ∨
    o.base.serializable = true ∨ o.base.countOnly = true ∨
    o.base.minModRev ≠ W64 0 ∨ o.base.maxModRev ≠ W64 0 ∨
    o.base.minCreateRev ≠ W64 0 ∨ o.base.maxCreateRev ≠ W64 0 ∨
    o.base.filterDelete = true ∨ o.base.filterPut = true ∨ o.base.createdNotify = true

/-- What `OpDelete(key, ...)` starts from: `Op{t: tDeleteRange, key: []byte(key)}`. -/
def OpFull.deleteInit (key : GoString) : OpFull := { OpFull.newOp with t := W64 3, key := key }

/-- The `Op` `OpDelete(key, opts...)` returns, for options with transformers `gs`. -/
def opDeleteModel (key : GoString) (gs : List (OpFull → OpFull)) : OpFull :=
  opFold gs (OpFull.deleteInit key)

/-- `OpDelete`'s `switch` panics: a lease, a limit, a revision, a sort, serializable,
count-only, a revision filter, an event filter or `createdNotify`. -/
def OpFull.deletePanics (o : OpFull) : Prop :=
  o.leaseID ≠ W64 0 ∨ o.base.limit ≠ W64 0 ∨ o.base.rev ≠ W64 0 ∨ o.base.sortSet = true ∨
    o.base.serializable = true ∨ o.base.countOnly = true ∨
    o.base.minModRev ≠ W64 0 ∨ o.base.maxModRev ≠ W64 0 ∨
    o.base.minCreateRev ≠ W64 0 ∨ o.base.maxCreateRev ≠ W64 0 ∨
    o.base.filterDelete = true ∨ o.base.filterPut = true ∨ o.base.createdNotify = true

/-- `OpDelete(key, opts...)` panics: both `WithPrefix` and `WithFromKey` (as `OpGet`), or the
`switch`. -/
def opDeletePanics (key : GoString) (gs : List (OpFull → OpFull)) : Prop :=
  opGetPanics gs ∨ (opDeleteModel key gs).deletePanics

section opdefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The sort option `p` (`op.sort`) holds, for good, `o`'s sort target and order, if set. -/
def opSortAt (p : Loc) (o : OpFull) : IProp GF :=
  if o.base.sortSet then
    iprop(p ↦□ ({ Target' := o.sortTarget, Order' := o.sortOrder } :
      go_etcd_io.etcd.client.v3.SortOption))
  else iprop(True)

instance opSortAt_persistent (p : Loc) (o : OpFull) : Persistent (opSortAt (GF := GF) p o) := by
  unfold opSortAt; split <;> infer_instance

/-- The `Op` value `op` is modelled by `o` (`opAt` and the other fields `OpFull` covers; the
key and the value are read-only byte slices, the sort option read-only). -/
def opFullAt (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) : IProp GF :=
  iprop(opAt op o.base ∗ op.key' ↦*□ o.key ∗
    ⌜op.t' = o.t ∧ op.keysOnly' = o.keysOnly ∧ op.isOptsWithPrefix' = o.withPrefix ∧
      op.isOptsWithFromKey' = o.withFromKey ∧ op.leaseID' = o.leaseID ∧
      op.ignoreValue' = o.ignoreValue ∧ op.ignoreLease' = o.ignoreLease ∧
      (o.rangeEndSet = false → op.end' = slice.nil)⌝ ∗
    op.val' ↦*□ o.val ∗ opSortAt op.sort' o)

instance opFullAt_persistent (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull) :
    Persistent (opFullAt (GF := GF) op o) := by
  unfold opFullAt; infer_instance

/-- The `OpOption` closure `f` changes an `Op` modelled by `o` into one modelled by `g o`. -/
def optSpec (f : GoFunc) (g : OpFull → OpFull) : IProp GF :=
  iprop(□ ∀ (opp : Loc) (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull),
    {{ opp ↦ op ∗ opFullAt op o }} (App (Val #f) (Val #opp))
    {{ (op' : go_etcd_io.etcd.client.v3.Op), RET #(); opp ↦ op' ∗ opFullAt op' (g o) }})

instance optSpec_persistent (f : GoFunc) (g : OpFull → OpFull) :
    Persistent (optSpec (GF := GF) f g) := by
  unfold optSpec; infer_instance

/-- The `[]OpOption` slice `sl` (read-only) holds closures with the transformers `gs`. -/
def optsAt (sl : GoSlice) (gs : List (OpFull → OpFull)) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦*□ fs ∗ ⌜fs.length = gs.length⌝ ∗
    □ ∀ (i : Nat) (f : GoFunc) (g : OpFull → OpFull), ⌜fs[i]? = some f⌝ -∗ ⌜gs[i]? = some g⌝ -∗
      optSpec f g)

instance optsAt_persistent (sl : GoSlice) (gs : List (OpFull → OpFull)) :
    Persistent (optsAt (GF := GF) sl gs) := by
  unfold optsAt; infer_instance

/-- No options: the nil slice. -/
theorem optsAt_nil : ⊢ optsAt (GF := GF) slice.nil [] := by
  unfold optsAt
  iexists ([] : List GoFunc)
  isplitl
  · iapply ownSlice_nil
  isplitl
  · ipureintro; rfl
  imodintro
  iintro %i %f %g %Hf %Hg
  simp at Hf

/-- **An `OpOption` closure that needs a resource** `R` (and gives it back): `f` changes an `Op`
modelled by `o` into one modelled by `g o`. For a closure that writes a variable it captured
(`WithSort(SortByKey, SortAscend)` rewrites its `order` to `SortNone`): a client calls an
`OpOption` slice's closures one at a time, in the caller's goroutine, so `R` (the variable)
passes from call to call; `optSpec` is the case without (`optSpec_res`).
`client/v3/experimental/recipes`' addition (`WithFirstKey`). -/
def optSpecRes (f : GoFunc) (g : OpFull → OpFull) (R : IProp GF) : IProp GF :=
  iprop(□ ∀ (opp : Loc) (op : go_etcd_io.etcd.client.v3.Op) (o : OpFull),
    {{ R ∗ opp ↦ op ∗ opFullAt op o }} (App (Val #f) (Val #opp))
    {{ (op' : go_etcd_io.etcd.client.v3.Op), RET #(); R ∗ opp ↦ op' ∗ opFullAt op' (g o) }})

/-- The `[]OpOption` slice `sl` (read-only) holds closures with the transformers `gs`, each needing
the resource `R` (`optSpecRes`). -/
def optsAtRes (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) : IProp GF :=
  iprop(∃ fs : List GoFunc, sl ↦*□ fs ∗ ⌜fs.length = gs.length⌝ ∗
    □ ∀ (i : Nat) (f : GoFunc) (g : OpFull → OpFull), ⌜fs[i]? = some f⌝ -∗ ⌜gs[i]? = some g⌝ -∗
      optSpecRes f g R)

instance optsAtRes_persistent (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF) :
    Persistent (optsAtRes sl gs R) := by
  unfold optsAtRes; infer_instance

end opdefs

-- The option models, for `simp [op_simps]` (`OpSimpAttr.lean`).
attribute [op_simps] opFold OpFull.newOp OpModel.zero opGetModel OpFull.getInit opDeleteModel OpFull.deleteInit
  opPutModel OpFull.putInit withLimitM withRevM withSerializableM withCountOnlyM
  withProgressNotifyM withCreatedNotifyM withRangeM withFromKeyM withPrefixM withLeaseM
  withMaxCreateRevM withMaxModRevM withMinModRevM withSortM withTopM withKeysOnlyM
  withIgnoreLeaseM withIgnoreValueM


/-! ## Lemmas about the option models -/

theorem opFold_take_succ (gs : List (OpFull → OpFull)) (o : OpFull) (n : Nat)
    (g : OpFull → OpFull) (h : gs[n]? = some g) :
    opFold (gs.take (n + 1)) o = g (opFold (gs.take n) o) :=
  foldl_apply_take_succ gs o n g h


/-! ## The size of the client's requests (2026-10-30)

The payload bounds the client's API asks of its callers, and their laws (`notes/decisions.md`, "The
encoded-size bound at grpc's send side"; the encoding's bounds against grpc's, `InvKVConn`). -/

section size

/-- **The fixed part of one request's encoding** (the request instances' `wireLen`): its scalar
fields and every field's tag and length (12 bytes a field at most: a tag of at most 2 bytes, a
varint of at most 10), with its own tag and length in the enclosing messages; the largest of
etcd's requests is a `RangeRequest` (13 fields) in a `RequestOp` in a `TxnRequest`
(`13·12 + 2·12 = 180`). -/
def wireSlack : Nat := 256

/-- **A bound on the encoding of the request an `OpFull` stands for** (a `PutRequest`,
`RangeRequest` or `DeleteRangeRequest`, alone or in a `RequestOp`): its key, range end and value,
and the fixed part. -/
def opWireLen (o : OpFull) : Nat := o.key.length + o.base.rangeEnd.length + o.val.length + wireSlack

/-- **A request's payload fits a gRPC message** (client API): the key, range end and value an
`OpFull` sends total at most `2 ^ 30` bytes (`opSizeOk.wire_lt`: its encoding is below
`grpcMsgMax`). A scope restriction: the code sends up to `2 ^ 32` bytes less the fixed part. -/
def opSizeOk (o : OpFull) : Prop := o.key.length + o.base.rangeEnd.length + o.val.length ≤ 2 ^ 30

/-- **A watch's request fits a gRPC message**: its key and range end at most `2 ^ 30` bytes (a watch
sends no value: `v3rpc.watchReqWireLen`). -/
def watchSizeOk (o : OpFull) : Prop := o.key.length + o.base.rangeEnd.length ≤ 2 ^ 30

instance (o : OpFull) : Decidable (watchSizeOk o) := by unfold watchSizeOk; infer_instance

/-- **The strings a request carries total at most `2 ^ 30` bytes** (the Auth API's). -/
def strsSizeOk (ss : List GoString) : Prop := (ss.map List.length).sum ≤ 2 ^ 30

instance (o : OpFull) : Decidable (opSizeOk o) := by unfold opSizeOk; infer_instance
instance (ss : List GoString) : Decidable (strsSizeOk ss) := by unfold strsSizeOk; infer_instance

/-! ### The payload of an `Op` built with options (2026-10-30) -/

theorem length_dropWhile_le {α : Type} (f : α → Bool) :
    ∀ l : List α, (l.dropWhile f).length ≤ l.length
  | [] => by simp
  | a :: l => by
    simp only [List.dropWhile_cons]
    split
    · have := length_dropWhile_le f l
      simp only [List.length_cons]; omega
    · simp

/-- A prefix's range end is no longer than the prefix (one byte for a prefix of `0xff`s). -/
theorem prefixRangeEnd_length_le (p : GoString) : (prefixRangeEnd p).length ≤ max p.length 1 := by
  unfold prefixRangeEnd
  have h := length_dropWhile_le (fun b => b == W8 255) p.reverse
  rw [List.length_reverse] at h
  split
  · simp only [List.length_cons, List.length_nil]; omega
  · rename_i b r hr
    rw [hr] at h
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at h ⊢
    omega

/-- **The key bound of an operation a client library sends** (`OpShape opKeyMax opKeyMax
opValMax`, and the key inputs of the libraries built on it: leasing, kubernetes, the k8s store):
its key and its range end at most `2 ^ 27` bytes, so that a few of them and a value fit a request's
`2 ^ 30`-byte payload bound (`opSizeOk`; `notes/decisions.md`, "The encoded-size bound at grpc's
send side", "Leasing's sizes"). Equal to etcd's key limit (`etcdKeyMax`), which is what lets a
client re-send a key it read. A shared limit: write the name, not the number
(`notes/bounds-plan.md`, B5). -/
@[word_unfold] def opKeyMax : Nat := 2 ^ 27

/-- **The value bound of an operation a client library sends** (`OpShape`'s third bound; see
`opKeyMax`): `2 ^ 28` bytes. -/
@[word_unfold] def opValMax : Nat := 2 ^ 28

/-- **An `Op`'s payload within bounds**: its key at most `K` bytes, its range end at most `E`, its
value at most `V`. -/
def OpShape (K E V : Nat) (o : OpFull) : Prop :=
  o.key.length ≤ K ∧ o.base.rangeEnd.length ≤ E ∧ o.val.length ≤ V

/-- **Options keeping an `Op`'s payload within bounds** (`OpShape K E V`): what `OpGet`, `OpPut`,
`OpDelete` and `OpWatch` with them build stays within them (`opSizeOk_opGetModel`, ...). Every
scalar option keeps any bounds (`optKeep_*`); `WithPrefix` and `WithFromKey` keep them when the
range end may be as long as the key and the key a byte (`withPrefixM_keep`, `withFromKeyM_keep`);
`WithRange(e)` when `e` is within `E` (`withRangeM_keep`). -/
def optsKeep (K E V : Nat) (gs : List (OpFull → OpFull)) : Prop :=
  ∀ g ∈ gs, ∀ o, OpShape K E V o → OpShape K E V (g o)

theorem optsKeep_nil (K E V : Nat) : optsKeep K E V [] := by
  intro g hg; cases hg

theorem optsKeep_cons {K E V : Nat} {g : OpFull → OpFull} {gs : List (OpFull → OpFull)}
    (hg : ∀ o, OpShape K E V o → OpShape K E V (g o)) (hgs : optsKeep K E V gs) :
    optsKeep K E V (g :: gs) := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with h | h
  · subst h; exact hg
  · exact hgs g' h

theorem optsKeep_append {K E V : Nat} {gs hs : List (OpFull → OpFull)}
    (h1 : optsKeep K E V gs) (h2 : optsKeep K E V hs) : optsKeep K E V (gs ++ hs) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h
  · exact h2 g h

/-- An option that changes neither the key, nor the range end, nor the value keeps any bounds. -/
theorem optKeep_of_eq {K E V : Nat} (g : OpFull → OpFull)
    (h : ∀ o, (g o).key = o.key ∧ (g o).base.rangeEnd = o.base.rangeEnd ∧ (g o).val = o.val) :
    ∀ o, OpShape K E V o → OpShape K E V (g o) := by
  intro o ho
  obtain ⟨h1, h2, h3⟩ := h o
  unfold OpShape at ho ⊢
  rw [h1, h2, h3]; exact ho

/-! The scalar options keep any bounds (they change neither key, nor range end, nor value). -/

theorem withLimitM_keep {K E V : Nat} (n : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withLimitM n o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withRevM_keep {K E V : Nat} (r : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withRevM r o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withSerializableM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withSerializableM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withCountOnlyM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withCountOnlyM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withProgressNotifyM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withProgressNotifyM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withCreatedNotifyM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withCreatedNotifyM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withLeaseM_keep {K E V : Nat} (id : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withLeaseM id o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withMaxCreateRevM_keep {K E V : Nat} (r : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withMaxCreateRevM r o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withMaxModRevM_keep {K E V : Nat} (r : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withMaxModRevM r o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withMinModRevM_keep {K E V : Nat} (r : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withMinModRevM r o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withSortM_keep {K E V : Nat} (t r : w64) :
    ∀ o, OpShape K E V o → OpShape K E V (withSortM t r o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withKeysOnlyM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withKeysOnlyM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withIgnoreLeaseM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withIgnoreLeaseM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)
theorem withIgnoreValueM_keep {K E V : Nat} :
    ∀ o, OpShape K E V o → OpShape K E V (withIgnoreValueM o) :=
  optKeep_of_eq _ (fun _ => ⟨rfl, rfl, rfl⟩)

theorem withPrefixM_keep {K E V : Nat} (hK : 1 ≤ K) (hKE : K ≤ E) :
    ∀ o, OpShape K E V o → OpShape K E V (withPrefixM o) := by
  intro o ho
  unfold OpShape at ho ⊢
  unfold withPrefixM
  split
  · simp only [List.length_cons, List.length_nil]; omega
  · have := prefixRangeEnd_length_le o.key
    refine ⟨ho.1, ?_, ho.2.2⟩
    show (prefixRangeEnd o.key).length ≤ E
    omega

theorem withFromKeyM_keep {K E V : Nat} (hK : 1 ≤ K) (hE : 1 ≤ E) :
    ∀ o, OpShape K E V o → OpShape K E V (withFromKeyM o) := by
  intro o ho
  unfold OpShape at ho ⊢
  unfold withFromKeyM
  refine ⟨?_, by simp only [List.length_cons, List.length_nil]; omega, ho.2.2⟩
  show (if o.key = [] then [W8 0] else o.key).length ≤ K
  split
  · simp only [List.length_cons, List.length_nil]; omega
  · exact ho.1

theorem withRangeM_keep {K E V : Nat} {e : GoString} (he : e.length ≤ E) :
    ∀ o, OpShape K E V o → OpShape K E V (withRangeM e o) := by
  intro o ho
  unfold OpShape at ho ⊢
  exact ⟨ho.1, he, ho.2.2⟩

theorem opShape_opFold {K E V : Nat} {gs : List (OpFull → OpFull)} (hg : optsKeep K E V gs)
    {o : OpFull} (ho : OpShape K E V o) : OpShape K E V (opFold gs o) := by
  unfold opFold
  induction gs generalizing o with
  | nil => exact ho
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun g' h => hg g' (List.mem_cons_of_mem _ h)) (hg g (List.mem_cons_self ..) o ho)

theorem opSizeOk_of_shape {K E V : Nat} {o : OpFull} (h : OpShape K E V o)
    (hs : K + E + V ≤ 2 ^ 30) : opSizeOk o := by
  unfold OpShape at h; unfold opSizeOk; omega

/-- **`OpGet(key, opts...)`'s payload fits** when the options keep bounds within `2 ^ 30` that
the key is within. -/
theorem opSizeOk_opGetModel {K E V : Nat} {key : GoString} {gs : List (OpFull → OpFull)}
    (hg : optsKeep K E V gs) (hk : key.length ≤ K) (hs : K + E + V ≤ 2 ^ 30) :
    opSizeOk (opGetModel key gs) :=
  opSizeOk_of_shape (opShape_opFold hg ⟨hk, by simp [OpFull.getInit, OpFull.newOp, OpModel.zero],
    by simp [OpFull.getInit, OpFull.newOp]⟩) hs

/-- `OpWatch(key, opts...)`'s (`watchSizeOk`: no value). -/
theorem watchSizeOk_opWatchModel {K E V : Nat} {key : GoString} {gs : List (OpFull → OpFull)}
    (hg : optsKeep K E V gs) (hk : key.length ≤ K) (hs : K + E ≤ 2 ^ 30) :
    watchSizeOk (opWatchModel key gs) := by
  have h := opShape_opFold hg (o := OpFull.getInit key) ⟨hk,
    by simp [OpFull.getInit, OpFull.newOp, OpModel.zero], Nat.zero_le _⟩
  unfold OpShape at h; unfold watchSizeOk opWatchModel; omega

/-- **A key watch fits** (`Watch(key, WithRev(r))`: no range end). -/
theorem watchSizeOk_keyWatch {key : GoString} (rev : w64) (h : key.length ≤ 2 ^ 30) :
    watchSizeOk (opWatchModel key [withRevM rev]) :=
  watchSizeOk_opWatchModel (K := 2 ^ 30) (E := 0) (V := 0)
    (optsKeep_cons (withRevM_keep rev) (optsKeep_nil _ _ _)) h (by decide)

/-- `OpPut(key, val, opts...)`'s: the value within `V` too. -/
theorem opSizeOk_opPutModel {K E V : Nat} {key val : GoString} {gs : List (OpFull → OpFull)}
    (hg : optsKeep K E V gs) (hk : key.length ≤ K) (hv : val.length ≤ V)
    (hs : K + E + V ≤ 2 ^ 30) : opSizeOk (opPutModel key val gs) :=
  opSizeOk_of_shape (opShape_opFold hg ⟨hk, by simp [OpFull.putInit, OpFull.newOp, OpModel.zero],
    by simpa [OpFull.putInit, OpFull.newOp] using hv⟩) hs

/-- `OpDelete(key, opts...)`'s. -/
theorem opSizeOk_opDeleteModel {K E V : Nat} {key : GoString} {gs : List (OpFull → OpFull)}
    (hg : optsKeep K E V gs) (hk : key.length ≤ K) (hs : K + E + V ≤ 2 ^ 30) :
    opSizeOk (opDeleteModel key gs) :=
  opSizeOk_of_shape (opShape_opFold hg ⟨hk, by simp [OpFull.deleteInit, OpFull.newOp, OpModel.zero],
    by simp [OpFull.deleteInit, OpFull.newOp]⟩) hs

/-- `strsSizeOk` of strings each within `N`, at most `M` of them, `M * N ≤ 2 ^ 30`. -/
theorem strsSizeOk_of_le {ss : List GoString} {N : Nat} (h : ∀ s ∈ ss, s.length ≤ N)
    (hM : ss.length * N ≤ 2 ^ 30) : strsSizeOk ss := by
  unfold strsSizeOk
  have : (ss.map List.length).sum ≤ ss.length * N := by
    induction ss with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) (by
        have : l.length * N ≤ (l.length + 1) * N := Nat.mul_le_mul_right _ (Nat.le_succ _)
        simp only [List.length_cons] at hM; omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
  omega

end size

end EtcdGrove
end Perennial
