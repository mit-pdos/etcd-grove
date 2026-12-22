/-
Lean-first (no Rocq counterpart).

# `kubernetes.Client.List`'s range is a page of the list (pure; k8s 7e-1, the Draft's §3.2)

`List` reads `[start, GetPrefixRangeEnd prefix)` with `WithLimit(opts.Limit)` and
`WithRev(opts.Revision)`, from a start key under the prefix; `srvRangeOk_page` shows the server's
answer to that range (`txn.srvRangeOk`, `txn.srvCount` with the total) is `pageKvsL`'s page and
count. `prefix_not_lt` moved here from the store's `ListPages` (k8s 7e-1).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.kubernetes.Defs
public import Proof.go_etcd_io.etcd.client.v3.PrefixRange

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s

section pure
variable [GooseExts]

/-- A prefix of a string is not above it. -/
theorem prefix_not_lt : ∀ (a b : GoString), a <+: b → ¬ go.GoStringLt b a
  | [], _, _ => go.goStringLt_not_nil _
  | x :: xs, b, h => by
    obtain ⟨t, rfl⟩ := h
    rw [List.cons_append, go.goStringLt_cons_iff]
    rintro (h | ⟨-, h⟩)
    · exact Int.lt_irrefl _ h
    · exact prefix_not_lt xs (xs ++ t) (List.prefix_append _ _) h

/-- Below a key not above which is `b`, below `b`'s prefix-free lower bound `a`: if `a ≤ b` and
`k ≥ b` then `k ≥ a`. -/
theorem not_lt_of_not_lt {a b k : GoString} (hab : ¬ go.GoStringLt b a)
    (hkb : ¬ go.GoStringLt k b) : ¬ go.GoStringLt k a := by
  intro hka
  by_cases hba : a = b
  · subst hba; exact hkb hka
  · by_cases hlt : go.GoStringLt a b
    · exact hkb (go.goStringLt_trans hka hlt)
    · exact hba (go.goStringLt_eq_of_not_lt hlt hab)

/-- A request range with a non-empty end, from `x`: the keys not below `x` in the range from the
empty key. -/
theorem inRange_split (x e k : GoString) (he : e ≠ []) :
    inRange x e k = (!decide (go.GoStringLt k x) && inRange [] e k) := by
  unfold inRange
  by_cases h0 : e = [W8 0]
  · simp [h0, go.goStringLt_not_nil]
  · simp only [he, h0, ↓reduceIte]; simp [go.goStringLt_not_nil]

/-- **`List`'s range from a start key under the prefix** selects the prefix's keys not below the
start key. -/
theorem inRange_page (pfx start k : GoString) (hst : pfx <+: start) :
    inRange start (prefixRangeEnd pfx) k =
      (kInScope pfx true k && !decide (go.GoStringLt k start)) := by
  have he := concurrency.prefixRangeEnd_ne_nil pfx
  rw [inRange_split start _ k he]
  simp only [kInScope, ↓reduceIte]
  by_cases hp : pfx = []
  · subst hp
    have h0 : prefixRangeEnd ([] : GoString) = [W8 0] := rfl
    simp [h0, inRange, go.goStringLt_not_nil]
  have hpr := concurrency.inRange_prefix pfx k hp
  rw [inRange_split pfx _ k he] at hpr
  have hsp := prefix_not_lt pfx start hst
  cases hk : decide (go.GoStringLt k start) <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hk
  · have hkp := not_lt_of_not_lt hsp hk
    simp only [hkp, decide_false, Bool.not_false, Bool.true_and] at hpr
    simp only [Bool.not_false, Bool.true_and, Bool.and_true]
    cases hb : inRange [] (prefixRangeEnd pfx) k
    · rw [hb] at hpr
      have : ¬ pfx <+: k := fun h => absurd (hpr.2 h) (by simp)
      simp [this]
    · rw [hb] at hpr
      simp [hpr.1 rfl]
  · simp

/-- `List`'s range on the wire: `OpGet(start, WithRange(GetPrefixRangeEnd(prefix)),
WithLimit(lim), WithRev(rev))`. -/
abbrev pageOp (pfx start : GoString) (rev lim : w64) : OpFull :=
  txn.rangeOpOf start (prefixRangeEnd pfx) rev lim (W32 0) (W32 0) false false false
    (W64 0) (W64 0) (W64 0) (W64 0)

theorem rangeWireOf_page (pfx start : GoString) (rev lim : w64) :
    rangeWireOf (opGetModel start [withRangeM (prefixRangeEnd pfx), withLimitM lim,
      withRevM rev]) = pageOp pfx start rev lim := rfl

/-- **`List`'s answer is a page** (the Draft's §3.2): the key-values of the server's answer to
`List`'s range are `pageKvsL`'s, and its count (with the total) the page's count. -/
theorem srvRangeOk_page (pfx start : GoString) (rev lim : w64) (s : KVStore)
    (kvs : List EtcdKv) (more : Bool) (hst : pfx <+: start) (hl : 0 ≤ sint.Z lim)
    (h : txn.srvRangeOk (pageOp pfx start rev lim) s.kvs kvs more) :
    kvs = (pageKvsL s pfx true start (limN lim)).1 ∧
      txn.srvCount (pageOp pfx start rev lim) s.kvs true =
        W64 ((pageKvsL s pfx true start (limN lim)).2 : Int) := by
  have hR : rangeIn s.kvs (pageOp pfx start rev lim) =
      s.kvs.filter (fun v => kInScope pfx true v.key && !decide (go.GoStringLt v.key start)) := by
    unfold rangeIn
    apply List.filter_congr
    intro v _
    exact inRange_page pfx start v.key hst
  generalize hsc : s.kvs.filter
    (fun v => kInScope pfx true v.key && !decide (go.GoStringLt v.key start)) = sc at hR
  have hpg : pageKvsL s pfx true start (limN lim) =
      (if limN lim = 0 then sc else sc.take (limN lim), sc.length) := by
    unfold pageKvsL; rw [hsc]
  rw [hpg]
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hsort, -, hkvs⟩ := h
    have hord : (pageOp pfx start rev lim).effSortOrder = W64 0 := by
      simp [OpFull.effSortOrder]
    have hL : L = txn.srvPre (pageOp pfx start rev lim) s.kvs := by
      obtain ⟨-, -, -, h4⟩ := hsort
      exact h4 (by rw [hord]; decide) (by rw [hord]; decide)
    have hid : txn.respKv (pageOp pfx start rev lim) = id := by funext v; simp [txn.respKv]
    have hr : txn.kvRead false = id := by funext v; simp [txn.kvRead]
    have hpre : txn.srvPre (pageOp pfx start rev lim) s.kvs =
        mvcc.takeLimit (mvcc.limitOf (txn.rangeLimitOf (pageOp pfx start rev lim))) sc := by
      unfold txn.srvPre
      rw [hR]
      simp [txn.fastKeysOnly, hr]
      try apply List.filter_eq_self.2
      intro v _
      simp [kvFilterOk]
    rw [hkvs, hL, hpre, hid, List.map_id]
    have hlim : (pageOp pfx start rev lim).base.limit = lim := rfl
    unfold txn.srvTrunc txn.srvMore
    rw [hlim]
    have hrl : txn.rangeLimitOf (pageOp pfx start rev lim) =
        (if 0 < sint.Z lim ∧ sint.Z lim < 2 ^ 63 - 1 then lim + W64 1 else lim) := by
      simp [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.isDefaultOrd, txn.hasRevFilters]
    rw [hrl]
    unfold limN
    by_cases h0 : 0 < sint.Z lim
    · have hn0 : sint.nat lim ≠ 0 := by unfold sint.nat; word
      simp only [h0, ↓reduceIte, hn0, true_and]
      by_cases hmx : sint.Z lim < 2 ^ 63 - 1
      · have hl1 : mvcc.limitOf (lim + W64 1) = some ((sint.Z lim).toNat + 1) := by
          unfold mvcc.limitOf
          have : sint.Z (lim + W64 1) = sint.Z lim + 1 := by word
          rw [this]; simp only [show 0 < sint.Z lim + 1 by omega, ↓reduceIte]; congr 1; omega
        simp only [hmx, ↓reduceIte, hl1, mvcc.takeLimit]
        unfold sint.nat
        by_cases hm : (sint.Z lim) < ((sc.take ((sint.Z lim).toNat + 1)).length : Int)
        · simp only [hm, decide_true, ↓reduceIte, List.take_take]
          congr 1; word
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_take] at hm
          rw [List.take_of_length_le (by word), List.take_of_length_le (by word)]
      · have hl1 : mvcc.limitOf lim = some (sint.Z lim).toNat := by
          unfold mvcc.limitOf; simp [h0]
        simp only [hmx, ↓reduceIte, hl1, mvcc.takeLimit]
        unfold sint.nat
        have hm : ¬ (sint.Z lim) < ((sc.take (sint.Z lim).toNat).length : Int) := by
          simp only [List.length_take]; word
        simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    · have hl1 : mvcc.limitOf lim = none := by unfold mvcc.limitOf; simp [h0]
      simp [h0, hl1, mvcc.takeLimit]
  · unfold txn.srvCount
    rw [hR]
    simp [mvcc.totalOf]

/-! ## A list's scope from a start key (the pages of a paginated read; from the store's `ListPages`,
`SyncPages`, 2026-12-22, #102 item 8: `client/v3/mirror`'s `SyncBase` pages the same way) -/

/-- **A list's scope** in the store `s`, in key order. -/
def scopeL (s : KVStore) (kp : GoString) (recur : Bool) : List EtcdKv :=
  s.kvs.filter fun v => kInScope kp recur v.key

/-- **A list's scope from the key `st`** (`pageKvsL`'s). -/
def fromL (s : KVStore) (kp : GoString) (recur : Bool) (st : GoString) : List EtcdKv :=
  s.kvs.filter fun v => kInScope kp recur v.key && !decide (go.GoStringLt v.key st)

theorem pageKvsL_eq (s : KVStore) (kp : GoString) (recur : Bool) (st : GoString) (l : Nat) :
    pageKvsL s kp recur st l =
      (if l = 0 then fromL s kp recur st else (fromL s kp recur st).take l,
        (fromL s kp recur st).length) := rfl

theorem goStringLt_append_zero :
    ∀ (a k : GoString), ¬ go.GoStringLt k (a ++ [W8 0]) ↔ go.GoStringLt a k
  | [], [] => ⟨fun h => absurd (go.goStringLt_nil_cons _ _) h,
      fun h => absurd h (go.goStringLt_irrefl _)⟩
  | [], x :: xs => by
    refine ⟨fun _ => go.goStringLt_nil_cons _ _, fun _ h => ?_⟩
    rw [List.nil_append, go.goStringLt_cons_iff] at h
    rcases h with h | ⟨-, h⟩
    · have h0 : uint.Z (W8 0) = 0 := rfl
      have hx : 0 ≤ uint.Z x := by simp only [uint.Z]; omega
      omega
    · exact go.goStringLt_not_nil _ h
  | b :: bs, [] => ⟨fun h => absurd (go.goStringLt_nil_cons _ _) h,
      fun h => absurd h (go.goStringLt_not_nil _)⟩
  | b :: bs, x :: xs => by
    rw [List.cons_append, go.goStringLt_cons_iff, go.goStringLt_cons_iff]
    have ih := goStringLt_append_zero bs xs
    by_cases hxb : x = b
    · subst hxb
      simp only [Int.lt_irrefl, false_or, true_and]
      exact ih
    · have hne : uint.Z x ≠ uint.Z b := by
        intro h; apply hxb; apply BitVec.eq_of_toNat_eq; simp only [uint.Z] at h; omega
      have hbx : ¬ b = x := fun h => hxb h.symm
      simp only [hxb, hbx, false_and, or_false]
      omega

theorem fromL_kp (s : KVStore) (kp : GoString) (recur : Bool) :
    fromL s kp recur kp = scopeL s kp recur := by
  unfold fromL scopeL
  apply List.filter_congr
  intro v _
  cases hs : kInScope kp recur v.key
  · rfl
  · have : ¬ go.GoStringLt v.key kp := by
      unfold kInScope at hs
      split at hs
      · exact prefix_not_lt _ _ (of_decide_eq_true hs)
      · rw [of_decide_eq_true hs]; exact go.goStringLt_irrefl _
    simp [this]

theorem fromL_sorted (s : KVStore) (kp : GoString) (recur : Bool) (st : GoString) :
    (fromL s kp recur st).Pairwise etcdKvLess :=
  (KVStore.kvs_sorted s).sublist List.filter_sublist

theorem scopeL_sorted (s : KVStore) (kp : GoString) (recur : Bool) :
    (scopeL s kp recur).Pairwise etcdKvLess :=
  (KVStore.kvs_sorted s).sublist List.filter_sublist

/-- In a key-sorted list, the elements after the `m`-th are those above it. -/
theorem drop_eq_filter_gt (l : List EtcdKv) (hl : l.Pairwise etcdKvLess) (m : Nat) (hm0 : 0 < m)
    (hm : m ≤ l.length) :
    l.drop m = l.filter fun v => decide (go.GoStringLt (l[m - 1]'(by omega)).key v.key) := by
  have hp := hl
  rw [← List.take_append_drop m l, List.pairwise_append] at hp
  obtain ⟨-, -, hcross⟩ := hp
  have hlast : l[m - 1]'(by omega) ∈ l.take m := by
    rw [List.mem_iff_getElem]
    exact ⟨m - 1, by simp; omega, by simp⟩
  generalize hk : (l[m - 1]'(by omega)).key = k0 at hlast ⊢
  conv => rhs; rw [← List.take_append_drop m l]
  rw [List.filter_append]
  have h1 : (l.take m).filter (fun v => decide (go.GoStringLt k0 v.key)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv hlt
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
    rw [List.getElem_take] at hjv
    subst hjv
    have hjm : j < m := by simp at hj; omega
    rcases Nat.lt_or_ge j (m - 1) with h | h
    · have h2 := (List.pairwise_iff_getElem.1 hl) j (m - 1) (by omega) (by omega) h
      unfold etcdKvLess at h2
      rw [hk] at h2
      exact go.goStringLt_asymm h2 (of_decide_eq_true hlt)
    · have : j = m - 1 := by omega
      subst this
      rw [hk] at hlt
      exact go.goStringLt_irrefl _ (of_decide_eq_true hlt)
  have h2 : (l.drop m).filter (fun v => decide (go.GoStringLt k0 v.key)) = l.drop m := by
    rw [List.filter_eq_self]
    intro v hv
    have := hcross _ hlast v hv
    unfold etcdKvLess at this
    rw [hk] at this
    exact decide_eq_true this
  rw [h1, h2, List.nil_append]

/-- From a page's last key and `"\x00"`, the scope after the page. -/
theorem fromL_next (s : KVStore) (kp : GoString) (recur : Bool) (st : GoString) (m : Nat)
    (hm0 : 0 < m) (hm : m ≤ (fromL s kp recur st).length) :
    fromL s kp recur (((fromL s kp recur st)[m - 1]'(by omega)).key ++ [W8 0]) =
      (fromL s kp recur st).drop m := by
  rw [drop_eq_filter_gt _ (fromL_sorted s kp recur st) m hm0 hm]
  generalize hkv : (fromL s kp recur st)[m - 1]'(by omega) = kv
  have hkvm : kv ∈ fromL s kp recur st := by rw [← hkv]; exact List.getElem_mem _
  have hkvst : ¬ go.GoStringLt kv.key st := by
    unfold fromL at hkvm
    have := (List.mem_filter.1 hkvm).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this.2
  unfold fromL
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  have h1 := goStringLt_append_zero kv.key v.key
  generalize kInScope kp recur v.key = a
  by_cases hb : go.GoStringLt kv.key v.key
  · have hc : ¬ go.GoStringLt v.key st := fun h => hkvst (go.goStringLt_trans hb h)
    have hd : ¬ go.GoStringLt v.key (kv.key ++ [W8 0]) := h1.2 hb
    rw [decide_eq_false hc, decide_eq_false hd, decide_eq_true hb]
  · have hd : go.GoStringLt v.key (kv.key ++ [W8 0]) :=
      Decidable.of_not_not (fun h => hb (h1.1 h))
    rw [decide_eq_true hd, decide_eq_false hb]
    try (cases a <;> rfl)

/-- **A page's `More`**: with a positive limit (below `2^63 - 1`), whether the scope from the start
key is longer than the limit. -/
theorem srvRangeOk_page_more (pfx start : GoString) (rev lim : w64) (s : KVStore)
    (kvs : List EtcdKv) (more : Bool) (hst : pfx <+: start) (h0 : 0 < sint.Z lim)
    (hmx : sint.Z lim < 2 ^ 63 - 1)
    (h : txn.srvRangeOk (pageOp pfx start rev lim) s.kvs kvs more) :
    more = decide (sint.nat lim < (fromL s pfx true start).length) := by
  have hR : rangeIn s.kvs (pageOp pfx start rev lim) = fromL s pfx true start := by
    unfold rangeIn fromL
    apply List.filter_congr
    intro v _
    exact inRange_page pfx start v.key hst
  obtain ⟨L, hsort, hmore, -⟩ := h
  have hord : (pageOp pfx start rev lim).effSortOrder = W64 0 := by
    simp [OpFull.effSortOrder]
  have hL : L = txn.srvPre (pageOp pfx start rev lim) s.kvs := by
    obtain ⟨-, -, -, h4⟩ := hsort
    exact h4 (by rw [hord]; decide) (by rw [hord]; decide)
  have hr : txn.kvRead false = id := by funext v; simp [txn.kvRead]
  have hpre : txn.srvPre (pageOp pfx start rev lim) s.kvs =
      mvcc.takeLimit (mvcc.limitOf (txn.rangeLimitOf (pageOp pfx start rev lim)))
        (fromL s pfx true start) := by
    unfold txn.srvPre
    rw [hR]
    simp [txn.fastKeysOnly, hr]
    try apply List.filter_eq_self.2
    intro v _
    simp [kvFilterOk]
  have hrl : txn.rangeLimitOf (pageOp pfx start rev lim) = lim + W64 1 := by
    have hmx' : sint.Z lim < 9223372036854775807 := by simpa using hmx
    simp [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.isDefaultOrd, txn.hasRevFilters, h0, hmx']
  have hl1 : mvcc.limitOf (lim + W64 1) = some ((sint.Z lim).toNat + 1) := by
    unfold mvcc.limitOf
    have : sint.Z (lim + W64 1) = sint.Z lim + 1 := by word
    rw [this]; simp only [show 0 < sint.Z lim + 1 by omega, ↓reduceIte]; congr 1; omega
  rw [hmore, hL, hpre, hrl, hl1]
  unfold txn.srvMore mvcc.takeLimit
  have hlim : (pageOp pfx start rev lim).base.limit = lim := rfl
  rw [hlim]
  apply decide_eq_decide.2
  simp only [List.length_take]
  have hn : sint.nat lim = (sint.Z lim).toNat := rfl
  rw [hn]
  constructor
  · rintro ⟨-, h⟩; omega
  · intro h; exact ⟨h0, by omega⟩

/-- **The next page's start key** (`syncPaginated`'s `string(lastKey) + "\x00"`): after a page
of `n` key-values cut by `More` (the scope from `st` longer than `n`), the scope from the next start
key is the rest. -/
theorem syncNext (s : KVStore) (kp st : GoString) (n : Nat) (hn : 0 < n)
    (hm : n < (fromL s kp true st).length) :
    ∃ kv, ((fromL s kp true st).take n).getLast? = some kv ∧
      fromL s kp true (kv.key ++ [W8 0]) = (fromL s kp true st).drop n := by
  refine ⟨(fromL s kp true st)[n - 1]'(by omega), ?_, ?_⟩
  · rw [List.getLast?_eq_getElem?]
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)]
    rw [List.getElem?_take]
    simp only [show n - 1 < n by omega, ↓reduceIte]
    exact List.getElem?_eq_getElem _
  · exact fromL_next s kp true st n hn (Nat.le_of_lt hm)

end pure

end k8s

end EtcdGrove
end Perennial
