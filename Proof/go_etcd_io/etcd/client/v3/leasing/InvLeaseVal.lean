/-
What a lease cache entry says, without its memory (`LeaseVal`), and which values a key's token may
hold for a cache state (`KeyOk`): the pure part of the per-key tokens (`leasingToks`,
`InvLeasingKV.lean`). Lean-first. See `decisions.md`, "Leasing: a token per key".
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeaseCacheLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.client.v3.leasing go_etcd_io.etcd.api.v3 leasing

/-- **What an entry says**: the revision `rev` of the response that created it, the response's
current header `hm`, the cached record `kv` (none: the key is absent), and the ghost facts of its
acquisition (`lease`, `acq`, see `LeaseEntry`). `li` is its identity (the entry's `*leaseKey`). -/
structure LeaseVal where
  li : Loc
  rev : w64
  hm : HdrM
  kv : Option EtcdKv
  lease : w64
  acq : Option EtcdKv

instance LeaseVal.countable : Pos.Countable LeaseVal :=
  .ofInjective (fun v => Pos.Countable.encode (v.li, v.rev, v.hm, v.kv, v.lease, v.acq))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-- An entry's value. -/
def LeaseEntry.val (e : LeaseEntry) : LeaseVal :=
  { li := e.li, rev := e.rev, hm := e.hm, kv := e.kv, lease := e.lease, acq := e.acq }

/-- `Update`'s change (`LeaseEntry.update`) for the put of `val` to `key` at the header `hm`: the
cached record (a fresh one, created at the put, if there is none) gets the next version and, if it
is older than the put, the put's value and revision, and the response the put's header. The lease
stays, whatever the put's. -/
def LeaseVal.upd (v : LeaseVal) (hm : HdrM) (key val : GoString) : LeaseVal :=
  let c : EtcdKv := v.kv.getD
    { key := key, createRev := hm.revision, modRev := W64 0, version := W64 0, value := [],
      lease := W64 0 }
  if sint.Z c.modRev < sint.Z hm.revision then
    { v with
      kv := some { c with version := c.version + W64 1, modRev := hm.revision, value := val }
      hm := hm }
  else { v with kv := some { c with version := c.version + W64 1 } }

/-- `delete`'s change (`LeaseEntry.del`) at the header `hm`. -/
def LeaseVal.del (v : LeaseVal) (hm : HdrM) : LeaseVal :=
  if sint.Z v.hm.revision ≤ sint.Z hm.revision then { v with kv := none, hm := hm } else v

theorem val_del (e : LeaseEntry) (h : Loc) (hm : HdrM) : (e.del h hm).val = e.val.del hm := by
  unfold LeaseEntry.del LeaseVal.del LeaseEntry.val
  simp only
  split <;> simp [LeaseEntry.kv]

theorem val_update (e : LeaseEntry) (p : Loc) (keySl : GoSlice) (key : GoString) (sl' : GoSlice)
    (h : Loc) (hm : HdrM) (valSl : GoSlice) (val : GoString) :
    (e.update (freshKv p keySl key hm.revision) sl' h hm valSl val).val = e.val.upd hm key val := by
  cases hk : e.kvs with
  | nil =>
    simp only [LeaseEntry.update, hk, ↓reduceIte, LeaseEntry.val, LeaseVal.upd, LeaseEntry.kv,
      List.head?_nil, Option.map_none, Option.getD_none, freshKv, CachedKv.bump]
    split <;> simp
  | cons c cs =>
    simp only [LeaseEntry.update, hk, reduceCtorEq, ↓reduceIte, LeaseEntry.val, LeaseVal.upd,
      LeaseEntry.kv, List.head?_cons, Option.map_some, Option.getD_some, CachedKv.bump]
    split <;> simp

/-- **What a cached get answers** for the value `v` and the get `o` (`getResult`). -/
def LeaseVal.get (o : OpFull) (v : LeaseVal) : Option EtcdKv :=
  v.kv.bind fun c =>
    if o.base.countOnly = true ∨ sint.Z c.modRev < sint.Z o.base.minModRev ∨
      (o.base.maxModRev ≠ W64 0 ∧ sint.Z o.base.maxModRev < sint.Z c.modRev) ∨
      sint.Z c.createRev < sint.Z o.base.minCreateRev ∨
      (o.base.maxCreateRev ≠ W64 0 ∧ sint.Z o.base.maxCreateRev < sint.Z c.createRev) then none
    else some (if o.keysOnly then { c with value := [] } else c)

theorem getResult_val (o : OpFull) (e : LeaseEntry) : getResult o e = e.val.get o := by
  unfold getResult LeaseVal.get LeaseEntry.val LeaseEntry.kv getEmpty
  cases e.kvs with
  | nil => simp
  | cons c cs =>
    simp only [List.head?_cons, Option.map_some, Option.bind_some, decide_eq_true_eq]

/-! ## The values a key's token may hold -/

section keys
variable [GooseExts]

/-- **The token of `k` may hold `v` in the state `st`**: `k`'s entry, if there is one, says `v`; if
`v`'s entry was evicted, it still says `v` (a `Get` that found it may read it after the eviction);
and `k`'s entry is none of the evicted ones. So eviction, which the monitors do without the token,
keeps the token's value. -/
structure KeyOk (st : LeaseCacheSt) (k : GoString) (v : Option LeaseVal) : Prop where
  entry : ∀ e, st.entries !! k = some e → v = some e.val
  frozen : ∀ e w, v = some w → (k, e) ∈ st.frozen → e.li = w.li → e.val = w
  live : ∀ e, st.entries !! k = some e → ∀ e', (k, e') ∈ st.frozen → e'.li ≠ e.li

/-- A step that every key's token survives unchanged (whoever has it). -/
def KeepKeys (st st' : LeaseCacheSt) : Prop := ∀ k v, KeyOk st k v → KeyOk st' k v

/-- What the token gives for an entry a `Get` found in a state `st0` and read in `st`. -/
theorem KeyOk.read {st0 st : LeaseCacheSt} {k : GoString} {v : Option LeaseVal}
    {e0 e : LeaseEntry} (h0 : KeyOk st0 k v) (h : KeyOk st k v)
    (he0 : st0.entries !! k = some e0) (hli : e0.li = e.li)
    (he : st.entries !! k = some e ∨ (k, e) ∈ st.frozen) : v = some e.val := by
  rcases he with he | he
  · exact h.entry e he
  · have hv := h0.entry e0 he0
    rw [hv, h.frozen e e0.val hv he hli.symm]

/-- `Rev`'s answer, for a key whose token is held. -/
theorem KeyOk.revOf {st : LeaseCacheSt} {k : GoString} {v : Option LeaseVal} (h : KeyOk st k v) :
    st.revOf k = W64 0 ∨ ∃ w, v = some w ∧ st.revOf k = w.rev := by
  unfold LeaseCacheSt.revOf
  cases he : st.entries !! k with
  | none => left; rfl
  | some e => right; exact ⟨e.val, h.entry e he, rfl⟩

theorem keyOk_none {st : LeaseCacheSt} {k : GoString} (h : st.entries !! k = none) :
    KeyOk st k none where
  entry e he := by rw [h] at he; cases he
  frozen e w hv := by cases hv
  live e he := by rw [h] at he; cases he

theorem keepKeys_refl (st : LeaseCacheSt) : KeepKeys st st := fun _ _ h => h

theorem KeepKeys.trans {a b c : LeaseCacheSt} (h1 : KeepKeys a b) (h2 : KeepKeys b c) :
    KeepKeys a c := fun k v h => h2 k v (h1 k v h)

/-- Entries and evicted entries alone matter. -/
theorem keepKeys_of_eq {st st' : LeaseCacheSt} (he : st'.entries = st.entries)
    (hf : st'.frozen = st.frozen) : KeepKeys st st' := by
  intro k v h
  constructor
  · rw [he]; exact h.entry
  · rw [hf]; exact h.frozen
  · rw [he, hf]; exact h.live

/-- An entry read without its waiter channel. -/
theorem waitcOnly_lookup {st st' : LeaseCacheSt} (h : WaitcOnly st st') {k : GoString}
    {e' : LeaseEntry} (hk : st'.entries !! k = some e') :
    ∃ e, st.entries !! k = some e ∧ e'.val = e.val ∧ e'.li = e.li := by
  have := h.2.2.2.2.2.2.2 k
  rw [hk] at this
  cases h2 : st.entries !! k with
  | none => rw [h2] at this; simp at this
  | some e =>
    rw [h2] at this
    simp only [Option.map_some, Option.some.injEq] at this
    refine ⟨e, rfl, ?_, ?_⟩
    · have := congrArg LeaseEntry.val this
      simpa [LeaseEntry.val, LeaseEntry.kv] using this
    · simpa using congrArg LeaseEntry.li this

theorem keepKeys_waitc {st st' : LeaseCacheSt} (h : WaitcOnly st st') : KeepKeys st st' := by
  have hf : st'.frozen = st.frozen := h.2.2.2.2.2.1
  intro k v hk
  constructor
  · intro e' he'
    obtain ⟨e, he, hv, -⟩ := waitcOnly_lookup h he'
    rw [hv]; exact hk.entry e he
  · rw [hf]; exact hk.frozen
  · intro e' he' f hfm
    obtain ⟨e, he, -, hl⟩ := waitcOnly_lookup h he'
    rw [hf] at hfm
    rw [hl]; exact hk.live e he f hfm

theorem keepKeys_removeEntry (k : GoString) (st : LeaseCacheSt) :
    KeepKeys st (st.removeEntry k) := by
  unfold LeaseCacheSt.removeEntry
  split
  · rename_i e0 h0
    intro k' v h
    by_cases hk : k = k'
    · subst hk
      constructor
      · intro e he; simp at he
      · intro e w hv hm hl
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm
          have := h.entry _ h0
          rw [hv] at this; cases this; rfl
        · exact h.frozen e w hv hm hl
      · intro e he; simp at he
    · constructor
      · intro e he
        simp only [GMap.lookup_delete_ne _ hk] at he
        exact h.entry e he
      · intro e w hv hm hl
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm; exact absurd rfl hk
        · exact h.frozen e w hv hm hl
      · intro e he f hm
        simp only [GMap.lookup_delete_ne _ hk] at he
        rcases List.mem_cons.1 hm with hm | hm
        · cases hm; exact absurd rfl hk
        · exact h.live e he f hm
  · exact keepKeys_refl st

theorem keepKeys_evict (k : GoString) (t : time.Time) (st : LeaseCacheSt) :
    KeepKeys st (st.evict k t) := by
  unfold LeaseCacheSt.evict
  split
  · exact (keepKeys_removeEntry k st).trans (keepKeys_of_eq rfl rfl)
  · exact keepKeys_refl st

theorem keepKeys_evictRange (k e : GoString) (t : time.Time) (st : LeaseCacheSt) :
    KeepKeys st (st.evictRange k e t) := by
  unfold LeaseCacheSt.evictRange
  split
  · exact (keepKeys_removeEntry k st).trans (keepKeys_of_eq rfl rfl)
  · exact keepKeys_refl st

/-- After an eviction the key has no entry: its token may be `none`. -/
theorem keyOk_evict (k : GoString) (t : time.Time) (st : LeaseCacheSt) :
    KeyOk (st.evict k t) k none := by
  apply keyOk_none
  unfold LeaseCacheSt.evict LeaseCacheSt.removeEntry
  cases h : st.entries !! k with
  | none => simp only [h]
  | some e => simp only [h]; exact GMap.lookup_delete _ _

/-- The entries map made anew, the entries evicted (the session monitor's reset). -/
theorem keepKeys_reset {st st' : LeaseCacheSt} (he : st'.entries = ∅)
    (hf : st'.frozen = st.entries.toList ++ st.frozen) : KeepKeys st st' := by
  intro k v h
  constructor
  · intro e hk; rw [he] at hk; simp at hk
  · intro e w hv hm hl
    rw [hf] at hm
    rcases List.mem_append.1 hm with hm | hm
    · have := h.entry e ((GMap.mem_toList _ _ _).1 hm)
      rw [hv] at this; cases this; rfl
    · exact h.frozen e w hv hm hl
  · intro e hk; rw [he] at hk; simp at hk

/-! ### Another key's entry added or changed -/

theorem keyOk_add_ne {k k' : GoString} (hk : k ≠ k') (e : LeaseEntry) (st : LeaseCacheSt)
    {v : Option LeaseVal} (h : KeyOk st k' v) : KeyOk (st.add k e) k' v := by
  have hfr : ∀ x, (k', x) ∈ (st.add k e).frozen → (k', x) ∈ st.frozen := by
    intro x hx
    rw [add_frozen] at hx
    split at hx
    · rcases List.mem_cons.1 hx with hx | hx
      · cases hx; exact absurd rfl hk
      · exact hx
    · exact hx
  constructor
  · intro x hx; rw [add_entries, GMap.lookup_insert_ne _ _ hk] at hx; exact h.entry x hx
  · intro x w hv hx hl; exact h.frozen x w hv (hfr x hx) hl
  · intro x hx f hf
    rw [add_entries, GMap.lookup_insert_ne _ _ hk] at hx
    exact h.live x hx f (hfr f hf)

theorem keyOk_modify_ne {k k' : GoString} (hk : k ≠ k') (f : LeaseEntry → LeaseEntry)
    (st : LeaseCacheSt) {v : Option LeaseVal} (h : KeyOk st k' v) : KeyOk (st.modify k f) k' v := by
  unfold LeaseCacheSt.modify
  split
  · constructor
    · intro x hx; simp only [GMap.lookup_insert_ne _ _ hk] at hx; exact h.entry x hx
    · exact h.frozen
    · intro x hx; simp only [GMap.lookup_insert_ne _ _ hk] at hx; exact h.live x hx
  · exact h

/-! ### The key's own entry added or changed: the token follows -/

/-- `Add`: the token becomes the new entry's value. -/
theorem keyOk_add (k : GoString) (e : LeaseEntry) (st : LeaseCacheSt)
    (hwf : LeaseCacheWf (st.add k e)) : KeyOk (st.add k e) k (some e.val) := by
  have hk : (st.add k e).entries !! k = some e := by rw [add_entries, GMap.lookup_insert]
  have hl : ∀ e', (k, e') ∈ (st.add k e).frozen → e'.li ≠ e.li :=
    fun e' he' => hwf.li_not_frozen k e hk (k, e') he'
  constructor
  · intro x hx; rw [hk] at hx; cases hx; rfl
  · intro x w hv hx hli; cases hv; exact absurd hli (hl x hx)
  · intro x hx f hf; rw [hk] at hx; cases hx; exact hl f hf

/-- An entry changed in place: the token follows the change if the key had an entry, else it may
be `none`. -/
theorem keyOk_modify (k : GoString) (f : LeaseEntry → LeaseEntry) (g : LeaseVal → LeaseVal)
    (hf : ∀ e, (f e).val = g e.val) (hg : ∀ v, (g v).li = v.li) (st : LeaseCacheSt)
    {v : Option LeaseVal} (h : KeyOk st k v) :
    ∃ v', KeyOk (st.modify k f) k v' ∧ (v' = none ∨ ∃ w, v = some w ∧ v' = some (g w)) := by
  cases he : st.entries !! k with
  | none =>
    refine ⟨none, ?_, Or.inl rfl⟩
    rw [modify_none k f st he]; exact keyOk_none he
  | some e =>
    have hv := h.entry e he
    refine ⟨some (g e.val), ?_, Or.inr ⟨e.val, hv, rfl⟩⟩
    rw [modify_some k f st e he]
    have hli : (f e).li = e.li := by
      have : (f e).val.li = e.val.li := by rw [hf, hg]
      exact this
    constructor
    · intro x hx; simp only [GMap.lookup_insert] at hx; cases hx; rw [hf]
    · intro x w hw hx hl
      cases hw
      exact absurd (by rw [hl, hg]; rfl) (h.live e he x hx)
    · intro x hx y hy; simp only [GMap.lookup_insert] at hx; cases hx
      rw [hli]; exact h.live e he y hy

theorem LeaseVal.upd_fields (v : LeaseVal) (hm : HdrM) (key val : GoString) :
    (v.upd hm key val).li = v.li ∧ (v.upd hm key val).rev = v.rev ∧
      (v.upd hm key val).lease = v.lease ∧ (v.upd hm key val).acq = v.acq := by
  unfold LeaseVal.upd; simp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem LeaseVal.del_fields (v : LeaseVal) (hm : HdrM) :
    (v.del hm).li = v.li ∧ (v.del hm).rev = v.rev ∧ (v.del hm).lease = v.lease ∧
      (v.del hm).acq = v.acq := by
  unfold LeaseVal.del; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

end keys

/-! ## A write's operations on a key's entry -/

section write
variable [GooseExts]

/-- The write `o` (a put or a delete; `t` is the `Op`'s type) touches `k`'s entry: its key is `k`,
or it deletes a range with `k` in it (`inRange`, the cache's). -/
def opTouches (k : GoString) (o : OpFull) : Prop :=
  (o.t = W64 2 ∧ o.key = k) ∨ (o.t = W64 3 ∧ o.base.rangeEnd = [] ∧ o.key = k) ∨
    (o.t = W64 3 ∧ o.base.rangeEnd ≠ [] ∧ leaseInRange k o.key o.base.rangeEnd = true)

/-- The write `o` names `k` (the guards of `guardKeys`, `tryModifyOp` and `revoke`). -/
def opNames (k : GoString) (o : OpFull) : Prop :=
  o.t ≠ W64 1 ∧ o.base.rangeEnd = [] ∧ o.key = k

open Classical in
/-- What the operation `o` of a transaction committed at the header `hm` does to `k`'s entry. -/
def LeaseVal.op (hm : HdrM) (k : GoString) (v : LeaseVal) (o : OpFull) : LeaseVal :=
  if opTouches k o then (if o.t = W64 2 then v.upd hm k o.val else v.del hm) else v

/-- The transaction's operations, in their order. -/
def LeaseVal.ops (hm : HdrM) (k : GoString) (os : List OpFull) (v : LeaseVal) : LeaseVal :=
  os.foldl (LeaseVal.op hm k) v

theorem LeaseVal.op_fields (hm : HdrM) (k : GoString) (v : LeaseVal) (o : OpFull) :
    (v.op hm k o).li = v.li ∧ (v.op hm k o).rev = v.rev ∧ (v.op hm k o).lease = v.lease ∧
      (v.op hm k o).acq = v.acq := by
  unfold LeaseVal.op
  split
  · split
    · exact v.upd_fields hm k o.val
    · exact v.del_fields hm
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem LeaseVal.ops_fields (hm : HdrM) (k : GoString) : ∀ (os : List OpFull) (v : LeaseVal),
    (v.ops hm k os).li = v.li ∧ (v.ops hm k os).rev = v.rev ∧ (v.ops hm k os).lease = v.lease ∧
      (v.ops hm k os).acq = v.acq
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | o :: os, v => by
    obtain ⟨h1, h2, h3, h4⟩ := LeaseVal.ops_fields hm k os (v.op hm k o)
    obtain ⟨g1, g2, g3, g4⟩ := v.op_fields hm k o
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4⟩

theorem LeaseVal.ops_untouched (hm : HdrM) (k : GoString) : ∀ (os : List OpFull) (v : LeaseVal),
    (∀ o ∈ os, ¬ opTouches k o) → v.ops hm k os = v
  | [], _, _ => rfl
  | o :: os, v, h => by
    have h1 : v.op hm k o = v := by
      unfold LeaseVal.op; rw [ite_eq_right (h o List.mem_cons_self)]
    show LeaseVal.ops hm k os (v.op hm k o) = v
    rw [h1]
    exact LeaseVal.ops_untouched hm k os v (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))

/-- **What a commit of the operations `os` at the header `hm` leaves in `k`'s token**: no entry, or
the entry it held, through the operations. (An entry evicted meanwhile is never brought back.) -/
def tokOps (hm : HdrM) (k : GoString) (os : List OpFull) (v v' : Option LeaseVal) : Prop :=
  v' = none ∨ ∃ w, v = some w ∧ v' = some (w.ops hm k os)

theorem tokOps_nil (hm : HdrM) (k : GoString) (v : Option LeaseVal) : tokOps hm k [] v v := by
  cases v with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w, rfl, rfl⟩

theorem tokOps_snoc {hm : HdrM} {k : GoString} {os : List OpFull} {o : OpFull}
    {v v1 v2 : Option LeaseVal} (h1 : tokOps hm k os v v1)
    (h2 : v2 = none ∨ ∃ w, v1 = some w ∧ v2 = some (w.op hm k o)) :
    tokOps hm k (os ++ [o]) v v2 := by
  rcases h2 with h2 | ⟨w, hw, h2⟩
  · exact Or.inl h2
  rcases h1 with h1 | ⟨w0, h0, h1⟩
  · rw [h1] at hw; cases hw
  · rw [h1] at hw; cases hw
    refine Or.inr ⟨w0, h0, ?_⟩
    rw [h2]; simp [LeaseVal.ops, List.foldl_append]

theorem tokOps_untouched {hm : HdrM} {k : GoString} {os : List OpFull} {v v' : Option LeaseVal}
    (hn : ∀ o ∈ os, ¬ opTouches k o) (h : tokOps hm k os v v') : v' = none ∨ v' = v := by
  rcases h with h | ⟨w, hw, h⟩
  · exact Or.inl h
  · right; rw [h, hw, LeaseVal.ops_untouched hm k os w hn]

/-- From no entry, none is left. -/
theorem tokOps_of_none {hm : HdrM} {k : GoString} {os : List OpFull} {v' : Option LeaseVal}
    (h : tokOps hm k os none v') (v : Option LeaseVal) : tokOps hm k os v v' := by
  rcases h with h | ⟨w, hw, -⟩
  · exact Or.inl h
  · cases hw

theorem tokOps_same {hm : HdrM} {k : GoString} {os : List OpFull}
    (hn : ∀ o ∈ os, ¬ opTouches k o) (v : Option LeaseVal) : tokOps hm k os v v := by
  cases v with
  | none => exact Or.inl rfl
  | some w => exact Or.inr ⟨w, rfl, by rw [LeaseVal.ops_untouched hm k os w hn]⟩

theorem LeaseVal.op_put (hm : HdrM) (w : LeaseVal) {o : OpFull} (h : o.t = W64 2) :
    w.op hm o.key o = w.upd hm o.key o.val := by
  unfold LeaseVal.op
  rw [ite_eq_left (show opTouches o.key o from Or.inl ⟨h, rfl⟩), ite_eq_left h]

theorem LeaseVal.del_del (w : LeaseVal) (hm : HdrM) : (w.del hm).del hm = w.del hm := by
  unfold LeaseVal.del
  split
  · simp
  · rename_i h; simp [h]

/-! ## The guard -/

/-- **The guard of a write that names `k`**, held on the state `s` it ran on: the lease record of
`k`, if any, was created no later than the entry the writer has for `k` (with no entry the guard's
bound is `0`, and etcd's revisions are positive: there is no record). -/
def keyGuarded (pfx k : GoString) (v : Option LeaseVal) (s : List EtcdKv) : Prop :=
  ∀ lv, kvOf s (pfx ++ k) = some lv → sint.Z lv.createRev ≤ 0 ∨
    ∃ w, v = some w ∧ sint.Z lv.createRev ≤ sint.Z w.rev


/-- **The revision `g` of a guard `CreateRevision(pfx ++ k) < g`**, for a writer whose entry for `k` is
`v`: at most `1` with no entry (it holds only if there is no lease record), and at most one more than
the entry's revision. -/
def guardRev (v : Option LeaseVal) (g : w64) : Prop :=
  sint.Z g ≤ 1 ∨ ∃ w, v = some w ∧ sint.Z g ≤ sint.Z w.rev + 1

/-- The guard on a key with no entry (such a write needs no right to change a leased key). -/
theorem guardRev_none {g : w64} (h : guardRev none g) : sint.Z g ≤ 1 := by
  rcases h with h | ⟨w, hw, -⟩
  · exact h
  · cases hw

/-- The guards' revision, `Rev(k) + 1`, with `k`'s token. -/
theorem KeyOk.guardRev {st : LeaseCacheSt} {k : GoString} {v : Option LeaseVal}
    (h : KeyOk st k v) : guardRev v (st.revOf k + W64 1) := by
  rcases h.revOf with h0 | ⟨w, hw, hr⟩
  · left; rw [h0]; decide
  · right; exact ⟨w, hw, by rw [hr]; word⟩

/-- A guard that held, read back. -/
theorem keyGuarded_of_guard {pfx k : GoString} {v : Option LeaseVal} {g : w64} {s : List EtcdKv}
    (hg : guardRev v g)
    (h : cmpHolds s (compareM (cmpKeyM .create (pfx ++ k)) .lt (.num g)) = true) :
    keyGuarded pfx k v s := by
  intro lv hlv
  have hmem := List.mem_of_find?_eq_some hlv
  have hkey : lv.key = pfx ++ k := by
    have := List.find?_some hlv; simpa using this
  have hsel : lv ∈ s.filter (fun v => inRange (pfx ++ k) [] v.key) := by
    refine List.mem_filter.2 ⟨hmem, ?_⟩
    simp [inRange, hkey]
  have hc : sint.Z lv.createRev < sint.Z g := by
    have hne : s.filter (fun v => inRange (pfx ++ k) [] v.key) ≠ [] := List.ne_nil_of_mem hsel
    simp only [cmpHolds, compareM, cmpKeyM, hne, ↓reduceIte] at h
    have := List.all_eq_true.1 h lv hsel
    simp only [cmpKv, CmpOp.holds, int64Cmp, cmpSign] at this
    grind
  rcases hg with hg | ⟨w, hw, hg⟩
  · left; omega
  · right; exact ⟨w, hw, by omega⟩

/-- The comparison the guards make, `CreateRevision(pfx ++ k) < Rev(k) + 1`, read back. -/
theorem keyGuarded_of_cmp {pfx k : GoString} {st : LeaseCacheSt} {v : Option LeaseVal}
    {s : List EtcdKv} (hk : KeyOk st k v)
    (h : cmpHolds s (compareM (cmpKeyM .create (pfx ++ k)) .lt (.num (st.revOf k + W64 1))) = true) :
    keyGuarded pfx k v s := keyGuarded_of_guard hk.guardRev h

theorem opTouches_put {k : GoString} {o : OpFull} (h : o.t = W64 2) : opTouches k o ↔ o.key = k := by
  unfold opTouches
  rw [h]
  constructor
  · rintro (h1 | h1 | h1)
    · exact h1.2
    · exact absurd h1.1 (by decide)
    · exact absurd h1.1 (by decide)
  · intro h1; exact Or.inl ⟨rfl, h1⟩

/-- A guard that held with no entry holds with any. -/
theorem keyGuarded_none {pfx k : GoString} {s : List EtcdKv} (h : keyGuarded pfx k none s)
    (v : Option LeaseVal) : keyGuarded pfx k v s := by
  intro lv hlv
  rcases h lv hlv with h | ⟨w, hw, -⟩
  · exact Or.inl h
  · cases hw

/-- **The caller's values `F` of its keys, `k`'s replaced by `v`.** -/
def tokSet (F : GoString → Option LeaseVal) (k : GoString) (v : Option LeaseVal) :
    GoString → Option LeaseVal := fun k' => if k' = k then v else F k'

theorem tokSet_same (F : GoString → Option LeaseVal) (k : GoString) (v : Option LeaseVal) :
    tokSet F k v k = v := by simp [tokSet]

theorem tokSet_ne (F : GoString → Option LeaseVal) {k k' : GoString} (h : k' ≠ k)
    (v : Option LeaseVal) : tokSet F k v k' = F k' := by simp [tokSet, h]

theorem tokSet_id (F : GoString → Option LeaseVal) (k : GoString) : tokSet F k (F k) = F := by
  funext k'; unfold tokSet; split
  · rename_i h; rw [h]
  · rfl

theorem tokSet_set (F : GoString → Option LeaseVal) (k : GoString) (v v' : Option LeaseVal) :
    tokSet (tokSet F k v) k v' = tokSet F k v' := by
  funext k'; unfold tokSet; split <;> simp_all

end write

end EtcdGrove
end Perennial
