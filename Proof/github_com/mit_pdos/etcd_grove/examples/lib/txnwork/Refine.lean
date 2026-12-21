/-
Lean-first (no Rocq counterpart).

# txnwork: the Go model against etcd's KV state (kvscw, #84, 2026-12-06)

The abstraction of etcd's KV state (`KVState`: the current store's key-values sorted by key, the
revision) to the Go mirror's store (`GSt`, `ModelLemmas.lean`): `gstOf σ`, each key-value's entry
(`entOf`: its value, mod revision, version, create revision; the lease dropped: the workload has none),
and the revision. Exact: what `mrun` computes on `gstOf σ` is what the server does at `σ`.

- `putIn key val ign`: the put input `callPut` serves (`Input{Kind: KPut, Key, Val, Ign}`);
  `mrunL_putIn_kind`: `mrun` of any put input is its.
- **`mrunL_putIn`**: for a flag word `Gen` draws (`0 ≤ ign < 4`), `mrun` of the put at `gstOf σ` is
  the server's put (`kvOpStep` of `putWireOf (opPutModel key val (putOptsM ign))`, what `cli.Put`
  sends) at `σ`: the state after it, and its output, a key-not-found refusal (`Fail 1`) exactly when
  the server refuses the put at `σ` (`putRefusedAt`), else the next revision.

The store lemmas: `setKeyL` is a sorted insertion (`setKeyL_eq_insR`, no premise), `btInsert`'s under
`entOf` (`map_btInsert_entOf`), and `lookupL` (a binary search) is the linear search on a sorted
store (`lookupL_sorted`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.OpTree
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Steps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.RunLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVRefused
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Perennial.Std.Word.Automation

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-! ## The abstraction -/

/-- **A key-value's entry** (the lease dropped). -/
def entOf (e : EtcdKv) : entry := ⟨e.key, (kvOfE e).R'⟩

/-- **The Go store of etcd's KV state**: the current key-values' entries, and the revision. -/
def gstOf (σ : KVState) : GSt := ⟨σ.kvs.map entOf, W64 (σ.rev : Int)⟩

/-- **`callPut`'s input**: a put of `key ↦ val` with the flags `ign`, asking for the previous key-value
when `prev` (SCW 11). -/
def putIn (key val : GoString) (ign : w64) (prev : Bool) : InM :=
  { zIn with kind := W64 1, key := key, val := val, ign := ign, prev := prev }

/-- **Every key-value's lease is `0`** (invariant `lease-zero`, SCW 11): the KV workload's store, whose
writers attach no lease (`LinkvOk.lz`); what the model's lease comparison (`holdsVRL`'s `CLease`,
`cmpInt(0, Num)`) reads. -/
def leaseZ (s : List EtcdKv) : Prop := ∀ v ∈ s, v.lease = W64 0

/-- The model's start store has no key-value, so `lease-zero` holds there. -/
theorem leaseZ_of_gst0 (σ : KVState) (h : gstOf σ = gSt0) : leaseZ σ.kvs := by
  have h0 : σ.kvs.map entOf = [] := congrArg GSt.kvs h
  intro v hv
  rw [List.map_eq_nil_iff.1 h0] at hv
  cases hv

/-! ## The store helpers -/

/-- `setKey`'s sorted insertion, recursively. -/
def insR (k : GoString) (r : VR) : List entry → List entry
  | [] => [⟨k, r⟩]
  | e :: es =>
    if go.GoStringLt e.key' k then e :: insR k r es
    else if e.key' = k then ⟨k, r⟩ :: es else ⟨k, r⟩ :: e :: es

theorem findL_cons (e : entry) (es : List entry) (k : GoString) :
    findL (e :: es) k = if go.GoStringLt e.key' k then findL es k + 1 else 0 := by
  unfold findL
  by_cases h : go.GoStringLt e.key' k <;> simp [h]

/-- **`setKey` is the sorted insertion** (no premise: `find` is the first entry not below `k`). -/
theorem setKeyL_eq_insR (k : GoString) (r : VR) : ∀ es : List entry, setKeyL es k r = insR k r es
  | [] => by simp [setKeyL, insR, findL]
  | e :: es => by
    have ih := setKeyL_eq_insR k r es
    simp only [setKeyL] at ih ⊢
    rw [findL_cons]
    by_cases h : go.GoStringLt e.key' k
    · rw [if_pos h]
      simp only [insR, if_pos h]
      rw [← ih]
      simp only [List.take_succ_cons, List.getElem?_cons_succ, List.cons_append]
      congr 3
      split <;> simp_all
    · rw [if_neg h]
      by_cases he : e.key' = k <;> simp [insR, h, he, go.goStringLt_irrefl]

/-- `btInsert` of key-values, as entries: the sorted insertion of the new one's entry. -/
theorem map_btInsert_entOf (nv : EtcdKv) :
    ∀ s : List EtcdKv, (btInsert etcdKvLess nv s).map entOf = insR nv.key (entOf nv).r' (s.map entOf)
  | [] => rfl
  | w :: ws => by
    have ih := map_btInsert_entOf nv ws
    simp only [btInsert, List.map_cons, insR]
    show _ = if go.GoStringLt w.key nv.key then _ else _
    by_cases h1 : go.GoStringLt w.key nv.key
    · simp only [etcdKvLess, h1, ite_true, List.map_cons, ih]
    · by_cases h2 : go.GoStringLt nv.key w.key
      · have hne : w.key ≠ nv.key := fun h => go.goStringLt_irrefl _ (h ▸ h2)
        simp only [etcdKvLess, h1, h2, ite_true, ite_false, List.map_cons, hne, entOf]
      · have he : w.key = nv.key := go.goStringLt_eq_of_not_lt h1 h2
        have hn : ¬ go.GoStringLt nv.key nv.key := go.goStringLt_irrefl _
        simp only [etcdKvLess, he, hn, ite_false, ite_true, List.map_cons, entOf]

/-- The linear search for `k`. -/
def findE (es : List entry) (k : GoString) : Option entry := es.find? (fun e => decide (e.key' = k))

theorem findE_map_entOf (s : List EtcdKv) (k : GoString) :
    findE (s.map entOf) k = (mvcc.findKey k s).map entOf := by
  unfold findE mvcc.findKey
  rw [List.find?_map]
  rfl

/-- **`lookup` (a binary search) on a sorted store is the linear search.** -/
theorem lookupL_sorted (k : GoString) :
    ∀ es : List entry, KeysSorted es →
      lookupL es k = match findE es k with | some e => (e.r', true) | none => (zVR, false)
  | [] => by intro; simp [lookupL, findE, findL]
  | e :: es => by
    intro hs
    have hs' : KeysSorted es := (List.pairwise_cons.1 hs).2
    have ih := lookupL_sorted k es hs'
    unfold lookupL at ih ⊢
    rw [findL_cons]
    by_cases h : go.GoStringLt e.key' k
    · have hne : e.key' ≠ k := fun h' => go.goStringLt_irrefl _ (h' ▸ h)
      simp only [h, ite_true, List.getElem?_cons_succ]
      rw [ih]
      simp [findE, List.find?_cons, hne]
    · simp only [h, ite_false, List.getElem?_cons_zero]
      by_cases he : e.key' = k
      · simp [findE, List.find?_cons, he]
      · simp only [he, ite_false]
        -- every later key is above `e`'s, which is above `k`
        have hgt : go.GoStringLt k e.key' := by
          rcases Classical.em (go.GoStringLt k e.key') with h2 | h2
          · exact h2
          · exact absurd (go.goStringLt_eq_of_not_lt h h2) he
        have hnone : es.find? (fun x => decide (x.key' = k)) = none := by
          rw [List.find?_eq_none]
          intro x hx hxk
          have hlt : go.GoStringLt e.key' x.key' := (List.pairwise_cons.1 hs).1 x hx
          simp only [decide_eq_true_eq] at hxk
          rw [hxk] at hlt
          exact go.goStringLt_asymm hlt hgt
        simp [findE, List.find?_cons, he, hnone]

/-- The current store's entries are sorted. -/
theorem keysSorted_gstOf (σ : KVState) : KeysSorted (gstOf σ).kvs := by
  unfold KeysSorted gstOf
  simp only
  rw [List.pairwise_map]
  exact σ.kvs_sorted

/-- **A lookup in `gstOf σ`** is the key's key-value at `σ`. -/
theorem lookupL_gstOf (σ : KVState) (k : GoString) :
    lookupL (gstOf σ).kvs k =
      match mvcc.findKey k σ.kvs with | some e => ((entOf e).r', true) | none => (zVR, false) := by
  rw [lookupL_sorted k _ (keysSorted_gstOf σ)]
  unfold gstOf
  simp only
  rw [findE_map_entOf]
  cases mvcc.findKey k σ.kvs <;> rfl

/-! ## The put -/

/-- `mrun` of a put input is `putIn`'s. -/
theorem mrunL_putIn_kind (x : InM) (st : GSt) (h : x.kind = W64 1) :
    mrunL x st = mrunL (putIn x.key x.val x.ign x.prev) st := by
  unfold mrunL putIn
  simp [h, prevOfL]

/-- The put `cli.Put(key, val, putOpts(ign)...)` sends. -/
theorem putWireOf_putOpts (key val : GoString) (ign : w64) :
    putWireOf (opPutModel key val (putOptsM ign)) =
      txn.putOpOf key val (W64 0) false (decide (ign &&& W64 1 ≠ W64 0))
        (decide (ign &&& W64 2 ≠ W64 0)) := by
  unfold putOptsM
  by_cases h1 : ign &&& W64 1 = W64 0 <;> by_cases h2 : ign &&& W64 2 = W64 0 <;>
    simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      decide_true, decide_false] <;>
    simp [putWireOf, opPutModel, opFold, OpFull.putInit, txn.putOpOf, withIgnoreValueM,
      withIgnoreLeaseM, OpFull.newOp, OpModel.zero]

/-- The put `cli.Put(key, val, prevOpts(putOpts(ign), prev)...)` sends (SCW 11): `putWireOf_putOpts`'s, asking
for the previous key-value when `prev`. -/
theorem putWireOf_prevOpts (key val : GoString) (ign : w64) (prev : Bool) :
    putWireOf (opPutModel key val (prevOptsM (putOptsM ign) prev)) =
      txn.putOpOf key val (W64 0) prev (decide (ign &&& W64 1 ≠ W64 0))
        (decide (ign &&& W64 2 ≠ W64 0)) := by
  cases prev
  · exact putWireOf_putOpts key val ign
  · have h := putWireOf_putOpts key val ign
    unfold opPutModel at h ⊢
    rw [opFold_prevOpts]
    simp only [ite_true]
    unfold putWireOf at h ⊢
    simp only [withPrevKVM]
    unfold txn.putOpOf at h ⊢
    simp only [OpFull.mk.injEq] at h
    simp [h]

/-- A put's step does not read its `PrevKV` flag. -/
theorem kvOpStep_putOpOf_prev (k v : GoString) (l : w64) (p a b : Bool) :
    kvOpStep (.put (txn.putOpOf k v l p a b)) = kvOpStep (.put (txn.putOpOf k v l false a b)) := by
  funext σ
  cases p <;> rfl

/-- A put's refusal does not read its `PrevKV` flag. -/
theorem putRefusedAt_putOpOf_prev (k v : GoString) (l : w64) (p a b : Bool) :
    putRefusedAt (txn.putOpOf k v l p a b) = putRefusedAt (txn.putOpOf k v l false a b) := by
  funext σ
  cases p <;> rfl

/-- `prevOpts` does not change the put's size. -/
theorem opSizeOk_put_prev (key val : GoString) (ign : w64) (prev : Bool)
    (h : opSizeOk (opPutModel key val (putOptsM ign))) :
    opSizeOk (opPutModel key val (prevOptsM (putOptsM ign) prev)) := by
  unfold opPutModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · exact h

/-- A flag word `Gen` draws is non-zero exactly when it has a flag. -/
theorem ign_ne_zero_iff (ign : w64) (h : 0 ≤ sint.Z ign ∧ sint.Z ign < 4) :
    ign ≠ W64 0 ↔ (ign &&& W64 1 ≠ W64 0 ∨ ign &&& W64 2 ≠ W64 0) := by
  have h4 : ign = W64 0 ∨ ign = W64 1 ∨ ign = W64 2 ∨ ign = W64 3 := by
    rcases (show sint.Z ign = 0 ∨ sint.Z ign = 1 ∨ sint.Z ign = 2 ∨ sint.Z ign = 3 by omega)
      with h' | h' | h' | h'
    · left; word
    · right; left; word
    · right; right; left; word
    · right; right; right; word
  rcases h4 with rfl | rfl | rfl | rfl <;> decide

theorem w64_succ (n : Nat) : W64 ((n + 1 : Nat) : Int) = W64 (n : Int) + W64 1 := by
  simp only [W64]
  rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]
  exact BitVec.ofInt_add _ _

/-- **A committed put, as entries**: `putIgn` at the next revision. -/
theorem gstOf_putCommit (σ : KVState) (o : OpFull) (key val : GoString) (ign : w64)
    (hok : o.key = key) (hval : o.val = val) (hiv : o.ignoreValue = decide (ign &&& W64 1 ≠ W64 0)) :
    gstOf (σ.commit [txn.putChangeOf o (mvcc.findKey key σ.kvs)]) =
      ⟨putIgnL (gstOf σ).kvs ((gstOf σ).rev + W64 1) key val ign, (gstOf σ).rev + W64 1⟩ := by
  unfold gstOf
  rw [KVState.commit_kvs _ _ (List.cons_ne_nil _ _), KVState.commit_rev _ _ (List.cons_ne_nil _ _)]
  simp only [w64_succ]
  congr 1
  simp only [mvcc.applyChanges, List.foldl_cons, List.foldl_nil, mvcc.applyChange, txn.putChangeOf,
    putKv, hok]
  rw [map_btInsert_entOf]
  have hl2 : lookupL (σ.kvs.map entOf) key =
      match mvcc.findKey key σ.kvs with | some e => ((entOf e).r', true) | none => (zVR, false) := by
    rw [lookupL_sorted key (σ.kvs.map entOf) (keysSorted_gstOf σ), findE_map_entOf]
    cases mvcc.findKey key σ.kvs <;> rfl
  unfold putIgnL putL
  simp only [hl2]
  have hf' : σ.kvs.find? (fun v => decide (v.key = key)) = mvcc.findKey key σ.kvs := rfl
  rw [hf']
  cases hf : mvcc.findKey key σ.kvs with
  | none =>
    by_cases h1 : ign &&& W64 1 = W64 0
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, zVR]
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, zVR]
  | some e =>
    have he : e.key = key := by
      have := List.find?_some (show σ.kvs.find? (fun v => decide (v.key = key)) = some e from hf)
      simpa using this
    by_cases h1 : ign &&& W64 1 = W64 0
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, he]
    · simp only [hiv, h1, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
          ite_true, ite_false, txn.putValOf, Bool.false_eq_true]
      simp [setKeyL_eq_insR, entOf, kvOfE, hval, he]

/-- `mrun` of the put `putIn`: refused at a missing key with a flag, else the put at the next revision. -/
theorem mrunL_putIn_eq (key val : GoString) (ign : w64) (prev : Bool) (st : GSt) :
    mrunL (putIn key val ign prev) st =
      if ign ≠ W64 0 ∧ (lookupL st.kvs key).2 = false then (st, failOutM (W64 1), [])
      else (⟨putIgnL st.kvs (st.rev + W64 1) key val ign, st.rev + W64 1⟩,
        { zOut with rev := st.rev + W64 1, prev := prevOfL (putIn key val ign prev) st.kvs [] }, []) := by
  unfold mrunL
  rw [if_neg (show ¬ (putIn key val ign prev).kind = W64 0 from (by decide : ¬ (W64 1 : w64) = W64 0)),
    if_pos (show (putIn key val ign prev).kind = W64 1 from rfl)]
  rfl

theorem ign_cases (ign : w64) (h : 0 ≤ sint.Z ign ∧ sint.Z ign < 4) :
    ign = W64 0 ∨ ign = W64 1 ∨ ign = W64 2 ∨ ign = W64 3 := by
  rcases (show sint.Z ign = 0 ∨ sint.Z ign = 1 ∨ sint.Z ign = 2 ∨ sint.Z ign = 3 by omega)
    with h' | h' | h' | h'
  · left; word
  · right; left; word
  · right; right; left; word
  · right; right; right; word

open Classical in
/-- **`mrun` of the put at `gstOf σ` is the server's put at `σ`** (see the file header). -/
theorem mrunL_putIn (σ : KVState) (key val : GoString) (ign : w64) (prev : Bool)
    (hign : 0 ≤ sint.Z ign ∧ sint.Z ign < 4) :
    mrunL (putIn key val ign prev) (gstOf σ) =
      (gstOf (kvOpStep (.put (putWireOf (opPutModel key val (putOptsM ign)))) σ),
        (if putRefusedAt (putWireOf (opPutModel key val (putOptsM ign))) σ then failOutM (W64 1)
         else { zOut with rev := W64 ((σ.rev + 1 : Nat) : Int),
                          prev := prevOfL (putIn key val ign prev) (gstOf σ).kvs [] }), []) := by
  rw [putWireOf_putOpts, mrunL_putIn_eq]
  generalize ho : txn.putOpOf key val (W64 0) false (decide (ign &&& W64 1 ≠ W64 0))
    (decide (ign &&& W64 2 ≠ W64 0)) = o
  have hok : o.key = key := by rw [← ho]; rfl
  have hval : o.val = val := by rw [← ho]; rfl
  have hiv : o.ignoreValue = decide (ign &&& W64 1 ≠ W64 0) := by rw [← ho]; rfl
  have hol : o.leaseID = W64 0 := by rw [← ho]; rfl
  have hnp : txn.needsPrev o = decide (ign ≠ W64 0) := by
    rw [← ho]
    rcases ign_cases ign hign with rfl | rfl | rfl | rfl <;> rfl
  have hstep : kvOpStep (.put o) σ =
      if (txn.needsPrev o && (mvcc.findKey o.key σ.kvs).isNone) = true then σ
      else σ.commit [txn.putChangeOf o (mvcc.findKey o.key σ.kvs)] := by
    simp only [kvOpStep, hol, KVState.leaseMissing_zero, ite_false]
  rw [hstep]
  unfold putRefusedAt
  rw [hok, hnp]
  have hl := lookupL_gstOf σ key
  have hc := gstOf_putCommit σ o key val ign hok hval hiv
  cases hf : mvcc.findKey key σ.kvs with
  | none =>
    rw [hf] at hl hc
    simp only at hl
    rw [hl]
    by_cases h : ign = W64 0
    · have c1 : ¬ (ign ≠ W64 0 ∧ (zVR, false).2 = false) := fun h' => h'.1 h
      have c2 : ¬ ((decide (ign ≠ W64 0) && (none : Option EtcdKv).isNone) = true) := by
        rw [h]; decide
      have c3 : ¬ (decide (ign ≠ W64 0) = true ∧ (none : Option EtcdKv).isNone = true) := by
        rw [h]; decide
      rw [if_neg c1, if_neg c2, if_neg c3, hc, w64_succ]
      rfl
    · have c1 : ign ≠ W64 0 ∧ (zVR, false).2 = false := ⟨h, rfl⟩
      have c2 : (decide (ign ≠ W64 0) && (none : Option EtcdKv).isNone) = true := by
        rw [decide_eq_true h]; rfl
      have c3 : decide (ign ≠ W64 0) = true ∧ (none : Option EtcdKv).isNone = true :=
        ⟨decide_eq_true h, rfl⟩
      rw [if_pos c1, if_pos c2, if_pos c3]
  | some e =>
    rw [hf] at hl hc
    simp only at hl
    rw [hl]
    have c1 : ¬ (ign ≠ W64 0 ∧ ((entOf e).r', true).2 = false) := fun h' => by simp at h'
    have c2 : ¬ ((decide (ign ≠ W64 0) && (some e).isNone) = true) := by simp
    have c3 : ¬ (decide (ign ≠ W64 0) = true ∧ (some e).isNone = true) := by simp
    rw [if_neg c1, if_neg c2, if_neg c3, hc, w64_succ]
    rfl

/-! ## The delete -/

/-- **`callDel`'s input**: a delete of `key` (or of `[key, e)`, or from `key` on), asking for the
previous key-values when `prev` (SCW 11). -/
def delIn (key e : GoString) (prev : Bool) : InM :=
  { zIn with kind := W64 2, key := key, end_ := e, prev := prev }

/-- `mrun` of a delete input is `delIn`'s. -/
theorem mrunL_delIn_kind (x : InM) (st : GSt) (h : x.kind = W64 2) :
    mrunL x st = mrunL (delIn x.key x.end_ x.prev) st := by
  unfold mrunL delIn
  simp [h, prevOfL]

/-- The delete `cli.Delete(key, delOpts(e)...)` sends: its key and its range end `e` (a key that is not
empty: `WithFromKey` makes an empty key `"\x00"`). -/
theorem deleteWireOf_delOpts (key e : GoString) (hk : key ≠ []) :
    (deleteWireOf (opDeleteModel key (delOptsM e))).key = key ∧
      (deleteWireOf (opDeleteModel key (delOptsM e))).base.rangeEnd = e := by
  unfold delOptsM endOptsM
  by_cases h1 : e = fromKeyS
  · subst h1
    simp [deleteWireOf, txn.deleteOpOf, opDeleteModel, opFold, OpFull.deleteInit, withFromKeyM, hk,
      fromKeyS]
  · by_cases h2 : e = []
    · subst h2
      simp [deleteWireOf, txn.deleteOpOf, opDeleteModel, opFold, OpFull.deleteInit, OpFull.newOp,
        OpModel.zero, fromKeyS]
    · simp [h1, h2, deleteWireOf, txn.deleteOpOf, opDeleteModel, opFold, OpFull.deleteInit, withRangeM]

/-- The delete `callDel` sends. -/
abbrev delW (key e : GoString) : OpFull := deleteWireOf (opDeleteModel key (delOptsM e))

/-- The delete `cli.Delete(key, prevOpts(delOpts(e), prev)...)` sends (SCW 11): `delW key e`, asking for the
previous key-values when `prev`. -/
abbrev delWP (key e : GoString) (prev : Bool) : OpFull :=
  deleteWireOf (opDeleteModel key (prevOptsM (delOptsM e) prev))

theorem delWP_fields (key e : GoString) (prev : Bool) :
    (delWP key e prev).key = (delW key e).key ∧
      (delWP key e prev).base.rangeEnd = (delW key e).base.rangeEnd ∧
      (delWP key e prev).base.prevKV = prev := by
  have hp := delModel_prevKV key e
  unfold delWP delW deleteWireOf opDeleteModel at *
  rw [opFold_prevOpts]
  cases prev
  · simp only [Bool.false_eq_true, ite_false]
    simp only [txn.deleteOpOf]
    refine ⟨by trivial, by trivial, ?_⟩
    first | exact hp | simpa using hp
  · simp [withPrevKVM, txn.deleteOpOf]

/-- `prevOpts` does not change the delete's range. -/
theorem rangeIn_delWP (s : List EtcdKv) (key e : GoString) (prev : Bool) :
    rangeIn s (delWP key e prev) = rangeIn s (delW key e) := by
  obtain ⟨h1, h2, -⟩ := delWP_fields key e prev
  unfold rangeIn
  rw [h1, h2]

/-- `prevOpts` does not change the delete's step. -/
theorem kvOpStep_delWP (key e : GoString) (prev : Bool) :
    kvOpStep (.deleteRange (delWP key e prev)) = kvOpStep (.deleteRange (delW key e)) := by
  funext σ
  show σ.commit (txn.delChanges σ.kvs (delWP key e prev)) = σ.commit (txn.delChanges σ.kvs (delW key e))
  unfold txn.delChanges
  rw [rangeIn_delWP]

/-- `prevOpts` does not change the delete's size. -/
theorem opSizeOk_del_prev (key e : GoString) (prev : Bool)
    (h : opSizeOk (opDeleteModel key (delOptsM e))) :
    opSizeOk (opDeleteModel key (prevOptsM (delOptsM e) prev)) := by
  unfold opDeleteModel at h ⊢
  rw [opFold_prevOpts]
  cases prev
  · exact h
  · exact h

/-- The model's range test is the client's. -/
theorem inRangeL_eq (k key e : GoString) : inRangeL k key e = inRange key e k := by
  unfold inRangeL inRange fromKeyS
  rfl

/-- In a sorted state, a single key's range is its key-value, if any. -/
theorem sel_one (k : GoString) :
    ∀ s : List EtcdKv, s.Pairwise etcdKvLess →
      s.filter (fun v => inRange k [] v.key) = (mvcc.findKey k s).toList
  | [], _ => by simp [mvcc.findKey]
  | w :: ws, hs => by
    rw [List.pairwise_cons] at hs
    have ih := sel_one k ws hs.2
    by_cases hw : w.key = k
    · have hnil : ws.filter (fun v => inRange k [] v.key) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hyk
        have hlt := hs.1 y hy
        simp only [inRange, if_true, decide_eq_true_eq] at hyk
        unfold etcdKvLess at hlt
        rw [hw, hyk] at hlt
        exact go.goStringLt_irrefl _ hlt
      have hf : mvcc.findKey k (w :: ws) = some w := by simp [mvcc.findKey, List.find?_cons, hw]
      rw [hf, List.filter_cons, if_pos (by simp [inRange, hw]), hnil]
      rfl
    · have hf : mvcc.findKey k (w :: ws) = mvcc.findKey k ws := by
        simp [mvcc.findKey, List.find?_cons, hw]
      rw [hf, ← ih]
      simp [List.filter_cons, inRange, hw]

/-- **A key-value of the store `σ` read back** (`KVStore.lookup`, as `kv.Put`'s `PrevKv` gives it): the
key's key-value at `σ`. -/
theorem store_lookup_toKv (σ : KVState) (k : GoString) :
    (σ.store.lookup k).map (KVRec.toKv k) = mvcc.findKey k σ.kvs := by
  have h := congrArg (fun m : KVStore => m.lookup k) (storeOf_kvs σ.store)
  simp only [storeOf_lookup] at h
  rw [← h, Option.map_map]
  show ((mvcc.findKey k σ.store.kvs).map (KVRec.toKv k ∘ KVRec.ofKv)) = mvcc.findKey k σ.store.kvs
  cases hf : mvcc.findKey k σ.store.kvs with
  | none => rfl
  | some kv =>
    have hk := List.find?_some hf
    simp only [decide_eq_true_eq] at hk
    cases kv
    simp_all [KVRec.toKv, KVRec.ofKv]

/-- **The model's previous key-value of a put** at `gstOf σ` (`prevOf(in, kvs, "")`): the key's, at
`σ`, when asked for. -/
theorem prevOfL_putIn (σ : KVState) (key val : GoString) (ign : w64) (prev : Bool) :
    prevOfL (putIn key val ign prev) (gstOf σ).kvs [] =
      if prev then ((mvcc.findKey key σ.kvs).toList).map kvOfE else [] := by
  cases prev
  · rfl
  · show (rangeAllL (σ.kvs.map entOf) key [] ⟨W64 0, W64 0, W64 0, false⟩).1 =
      ((mvcc.findKey key σ.kvs).toList).map kvOfE
    rw [show (rangeAllL (σ.kvs.map entOf) key [] ⟨W64 0, W64 0, W64 0, false⟩).1 =
        ((σ.kvs.map entOf).filter (fun x => inRangeL x.key' key [])).map
          (fun x => (⟨x.key', x.r'⟩ : KV)) by first | rfl | simp [rangeAllL, effOrderL]]
    rw [List.filter_map, List.map_map, ← sel_one key σ.kvs σ.kvs_sorted]
    rfl

/-- **The model's previous key-values of a delete** at `gstOf σ` (`prevOf(in, kvs, end)`): the range's,
at `σ`, when asked for. -/
theorem prevOfL_delIn (σ : KVState) (key e : GoString) (prev : Bool) (o : OpFull)
    (hsel : rangeIn σ.kvs o = σ.kvs.filter (fun v => inRange key e v.key)) :
    prevOfL (delIn key e prev) (gstOf σ).kvs (delIn key e prev).end_ =
      if prev then (rangeIn σ.kvs o).map kvOfE else [] := by
  cases prev
  · rfl
  · show (rangeAllL (σ.kvs.map entOf) key e ⟨W64 0, W64 0, W64 0, false⟩).1 =
      (rangeIn σ.kvs o).map kvOfE
    rw [show (rangeAllL (σ.kvs.map entOf) key e ⟨W64 0, W64 0, W64 0, false⟩).1 =
        ((σ.kvs.map entOf).filter (fun x => inRangeL x.key' key e)).map
          (fun x => (⟨x.key', x.r'⟩ : KV)) by first | rfl | simp [rangeAllL, effOrderL]]
    rw [hsel, List.filter_map, List.map_map]
    rfl

/-- **`mrun` of the delete at `gstOf σ` is the server's delete at `σ`** (a store of fewer than `2^63`
key-values: a workload's has at most `NKeys`, `kvs_length_le_wks`): the state after it, and its output,
the revision after it and the number of key-values in the range. -/
theorem mrunL_delIn (σ : KVState) (key e : GoString) (prev : Bool) (hk : key ≠ [])
    (hlen : σ.kvs.length < 2 ^ 63) :
    mrunL (delIn key e prev) (gstOf σ) =
      (gstOf (kvOpStep (.deleteRange (delW key e)) σ),
        { zOut with rev := W64 ((kvOpStep (.deleteRange (delW key e)) σ).rev : Int),
                    n := W64 ((rangeIn σ.kvs (delW key e)).length : Int),
                    prev := if prev then (rangeIn σ.kvs (delW key e)).map kvOfE else [] }, []) := by
  obtain ⟨hwk, hwe⟩ := deleteWireOf_delOpts key e hk
  unfold delW
  generalize deleteWireOf (opDeleteModel key (delOptsM e)) = o at hwk hwe ⊢
  have hsel : rangeIn σ.kvs o = σ.kvs.filter (fun v => inRange key e v.key) := by
    unfold rangeIn; rw [hwk, hwe]
  have hfil : (σ.kvs.map entOf).filter (fun x => inRangeL x.key' key e) =
      (rangeIn σ.kvs o).map entOf := by
    rw [hsel, List.filter_map]
    congr 1
  have hfil' : (σ.kvs.map entOf).filter (fun x => !inRangeL x.key' key e) =
      (σ.kvs.filter (fun v => !inRange key e v.key)).map entOf := by
    rw [List.filter_map]
    congr 1
  have hkeys : σ.kvs.filter (fun v => !decide (v.key ∈ (rangeIn σ.kvs o).map EtcdKv.key)) =
      σ.kvs.filter (fun v => !inRange key e v.key) := by
    apply List.filter_congr
    intro v hv
    rw [hsel]
    congr 1
    by_cases hin : inRange key e v.key = true
    · simp only [hin, decide_eq_true_eq]
      exact List.mem_map.2 ⟨v, List.mem_filter.2 ⟨hv, hin⟩, rfl⟩
    · simp only [Bool.not_eq_true] at hin
      simp only [hin, decide_eq_false_iff_not]
      intro hm
      obtain ⟨w, hw, hwk'⟩ := List.mem_map.1 hm
      have := (List.mem_filter.1 hw).2
      rw [hwk'] at this
      rw [this] at hin
      cases hin
  have hlen' : (rangeIn σ.kvs o).length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (by rw [hsel]; exact List.length_filter_le _ _) hlen
  have hp := prevOfL_delIn σ key e prev o hsel
  unfold mrunL
  rw [hp, if_neg (show ¬ (delIn key e prev).kind = W64 0 from (by decide : ¬ (W64 2 : w64) = W64 0)),
    if_neg (show ¬ (delIn key e prev).kind = W64 1 from (by decide : ¬ (W64 2 : w64) = W64 1)),
    if_pos (show (delIn key e prev).kind = W64 2 from rfl)]
  unfold delIn delRangeL
  simp only
  unfold gstOf
  simp only
  rw [hfil, hfil', List.length_map]
  unfold kvOpStep txn.delChanges
  simp only
  by_cases h0 : rangeIn σ.kvs o = []
  · have hc : (rangeIn σ.kvs o).map (fun v => mvcc.Change.del v.key) = [] := by rw [h0]; rfl
    rw [hc]
    have hz : ¬ (0 < sint.Z (W64 ((rangeIn σ.kvs o).length : Int))) := by rw [h0]; decide
    rw [if_neg hz]
    simp only [KVState.commit, ite_true]
    rw [h0]
    have hf : σ.kvs.filter (fun v => !inRange key e v.key) = σ.kvs := by
      rw [List.filter_eq_self]
      intro v hv
      have : inRange key e v.key = false := by
        cases hh : inRange key e v.key
        · rfl
        · have : v ∈ rangeIn σ.kvs o := by rw [hsel]; exact List.mem_filter.2 ⟨hv, hh⟩
          rw [h0] at this; cases this
      simp [this]
    cases prev <;> rfl
  · have hpos : 0 < (rangeIn σ.kvs o).length := List.length_pos_iff.2 h0
    have hz : 0 < sint.Z (W64 ((rangeIn σ.kvs o).length : Int)) := by word
    rw [if_pos hz]
    have hne : (rangeIn σ.kvs o).map (fun v => mvcc.Change.del v.key) ≠ [] := by
      simpa using h0
    rw [KVState.commit_kvs _ _ hne, KVState.commit_rev _ _ hne, w64_succ]
    have hm : (rangeIn σ.kvs o).map (fun v => mvcc.Change.del v.key) =
        ((rangeIn σ.kvs o).map EtcdKv.key).map mvcc.Change.del := by
      rw [List.map_map]; rfl
    rw [hm, txn.applyChanges_dels, hkeys]

/-- A good store (`GoodSt`: of workload keys) has fewer than `2^63` key-values. -/
theorem goodSt_len (σ : KVState) (h : GoodSt (gstOf σ)) : σ.kvs.length < 2 ^ 63 := by
  have := kvs_length_le_wks _ h.1 h.2
  unfold gstOf at this
  simp only [List.length_map] at this
  omega

end pure

end etcd_txnlin
end EtcdGrove
end Perennial
