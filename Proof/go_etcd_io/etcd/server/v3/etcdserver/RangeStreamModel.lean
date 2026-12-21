/-
**The streamed range, purely** (#101 item 7, stage 1, 2026-12-21; invariant I-R): what
`rangeStream`'s chunks are (`RangeChunkM`), the read they are served from (`RangeRead`), and the
facts that tie them to the range's result (`rangeChunkAt`), with the lemmas its proof needs about one
page (`txn.Range` of the request rewritten at the next key, `pageOp`).

- `streamKvs o st`: the range's key-values as a response carries them (keys-only drops the value, a
  fast keys-only read the lease too), in key order; `streamLen o st`: how many the stream sends (the
  request's limit's first, all without a positive limit).
- `rangeExact o sv`: the request is served exactly: key order (`SortTarget = KEY`, no or ascending
  order), no revision filter, a revision `≥ 0`, fewer than `2 ^ 62` keys in the range at the read.
  Outside it the Go code's pages do not make up the result: a non-key target without an order is
  sorted by the target and cut by key (`issues/etcd-rangestream-sort-none.md`), a negative revision is
  read anew on every page (`nonissues/etcd-rangestream-negative-revision-unpinned.md`), and the size
  bound keeps `count` (an `int64`) and a page at limit `MaxInt64` exact.
- `rangeChunkAt o sv k c`: the chunk `c`, sent after `k` key-values, is the slice at offset `k` of
  `streamKvs o sv.st`; a chunk before the last ends before `streamLen`, the last at it, with the
  header revision of the read, `Count` the range's (`txn.srvCount … true`) and `More` the limit's
  (`txn.srvMore`); a count-only request's one chunk has no key-values.
- the page lemmas: `srvRangeOk_exact` (a page of an exact request is the first `limit` of what is left),
  `rangeIn_next` (the keys after the page's last, `lastKey ++ [0]`, are the rest), `srvRangeOk_weak`
  (any request: a page's keys are the range's, `More` only after `limit ≥ 1` keys), `stateAt_prefix`
  (two certified logs, one a prefix of the other, agree at a revision both reach).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas
public import Proof.go_etcd_io.etcd.server.v3.auth.Model

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open mvcc

/-! ## The chunks and the read -/

/-- **A chunk of a streamed range** (I-R), purely: its key-values, and on the last chunk only
(`fin`) its header revision, `Count` and `More`. -/
structure RangeChunkM where
  kvs : List EtcdKv
  fin : Option (w64 × w64 × Bool)

/-- **The read a streamed range is served from** (I-R): the log of its first page (the committed log
the store read it at) and the revision read (`rangeRev` of the request's revision at that log's last
revision). -/
structure RangeRead where
  log : mvcc.Log
  rv : Nat

/-- The state the read sees. -/
def RangeRead.st (sv : RangeRead) : List EtcdKv := mvcc.stateAt sv.log sv.rv

/-- The header revision of the read (its log's last revision). -/
def RangeRead.hdr (sv : RangeRead) : w64 := W64 ((sv.log.length : Int) - 1)

namespace rstream

/-- (I-R) The request `o` rewritten for a page: at the key `k`, the revision `rev`, the limit
`limit` (what `rangeStream` writes into `r.Key`, `r.Revision`, `r.Limit`). -/
def pageOp (o : OpFull) (k : GoString) (rev limit : w64) : OpFull :=
  { o with key := k, base := { o.base with rev := rev, limit := limit } }

/-- A request's predicate fields with the key, revision and limit replaced are its `pageOp`. -/
theorem rangeOpOf_page (k k' re : GoString) (rev rev' lim lim' : w64) (order target : w32)
    (ser ko co : Bool) (a b c d : w64) :
    txn.rangeOpOf k' re rev' lim' order target ser ko co a b c d =
      pageOp (txn.rangeOpOf k re rev lim order target ser ko co a b c d) k' rev' lim' := rfl

/-- (I-R) The request is in key order with no revision filter (`SortTarget = KEY`, `SortOrder`
`NONE` or `ASCEND`): mvcc's order is the response's. -/
def exactOrd (o : OpFull) : Prop :=
  o.sortTarget = W64 0 ∧ (o.sortOrder = W64 0 ∨ o.sortOrder = W64 1) ∧ txn.hasRevFilters o = false

/-- (I-R) The range's key-values as a response carries them, in key order. -/
def streamKvs (o : OpFull) (st : List EtcdKv) : List EtcdKv :=
  (rangeIn st o).map (fun v => txn.respKv o (txn.kvRead (txn.fastKeysOnly o) v))

/-- (I-R) How many key-values the stream sends: the request's limit's first, all without a
positive limit. -/
def streamLen (o : OpFull) (st : List EtcdKv) : Nat :=
  (takeLimit (limitOf o.base.limit) (rangeIn st o)).length

end rstream

/-- **The streamed range `o` is served exactly at the read `sv`** (I-R; the file header): key order,
no revision filter, a revision `≥ 0`, fewer than `2 ^ 62` keys in the range. -/
def rangeExact (o : OpFull) (sv : RangeRead) : Prop :=
  rstream.exactOrd o ∧ 0 ≤ sint.Z o.base.rev ∧ (rangeIn sv.st o).length < 2 ^ 62

/-- **The chunk `c`, sent after `k` key-values, is the stream's at the read `sv`** (I-R): for a
count-only request, the one chunk, with no key-values, the read's header revision and the range's
count; else the slice at offset `k` of the result (`rstream.streamKvs`), before its end
(`rstream.streamLen`) if not the last, ending at it if the last, with the read's header revision,
the range's count and `More` as a unary `Range` with `withTotalCount` gives them. -/
def rangeChunkAt (o : OpFull) (sv : RangeRead) (k : Nat) (c : RangeChunkM) : Prop :=
  if o.base.countOnly then
    c.kvs = [] ∧ k = 0 ∧ c.fin = some (sv.hdr, txn.srvCount o sv.st true, false)
  else
    c.kvs = ((rstream.streamKvs o sv.st).drop k).take c.kvs.length ∧
    match c.fin with
    | none => k + c.kvs.length < rstream.streamLen o sv.st
    | some (h, n, m) => k + c.kvs.length = rstream.streamLen o sv.st ∧ h = sv.hdr ∧
        n = txn.srvCount o sv.st true ∧ m = txn.srvMore o (rangeIn sv.st o)

namespace rstream

/-! ## The page lemmas -/

theorem rangeIn_eq (st : List EtcdKv) (o : OpFull) :
    rangeIn st o = st.filter (fun v => inRange o.key o.base.rangeEnd v.key) := rfl

/-- `rangeIn` reads only the key and the range end. -/
theorem rangeIn_congr (st : List EtcdKv) (o o' : OpFull) (hk : o.key = o'.key)
    (he : o.base.rangeEnd = o'.base.rangeEnd) : rangeIn st o = rangeIn st o' := by
  simp only [rangeIn_eq, hk, he]

theorem pageOp_key (o : OpFull) (k : GoString) (rev limit : w64) : (pageOp o k rev limit).key = k := rfl
theorem pageOp_rangeEnd (o : OpFull) (k : GoString) (rev limit : w64) :
    (pageOp o k rev limit).base.rangeEnd = o.base.rangeEnd := rfl
theorem pageOp_limit (o : OpFull) (k : GoString) (rev limit : w64) :
    (pageOp o k rev limit).base.limit = limit := rfl
theorem pageOp_rev (o : OpFull) (k : GoString) (rev limit : w64) :
    (pageOp o k rev limit).base.rev = rev := rfl
theorem pageOp_countOnly (o : OpFull) (k : GoString) (rev limit : w64) :
    (pageOp o k rev limit).base.countOnly = o.base.countOnly := rfl
theorem pageOp_exactOrd (o : OpFull) (k : GoString) (rev limit : w64) :
    exactOrd (pageOp o k rev limit) ↔ exactOrd o := Iff.rfl
theorem pageOp_respKv (o : OpFull) (k : GoString) (rev limit : w64) :
    txn.respKv (pageOp o k rev limit) = txn.respKv o := rfl
theorem pageOp_fast (o : OpFull) (k : GoString) (rev limit : w64) :
    txn.fastKeysOnly (pageOp o k rev limit) = txn.fastKeysOnly o := rfl

/-- The stream's key-values of a page depend only on its range (`rangeIn`). -/
theorem streamKvs_page (st : List EtcdKv) (o : OpFull) (k : GoString) (rev limit : w64) :
    streamKvs (pageOp o k rev limit) st =
      (rangeIn st (pageOp o k rev limit)).map
        (fun v => txn.respKv o (txn.kvRead (txn.fastKeysOnly o) v)) := rfl

/-- The revision filters of a request without any pass every key-value. -/
theorem kvFilterOk_none (o : OpFull) (h : txn.hasRevFilters o = false) (v : EtcdKv) :
    kvFilterOk o v = true := by
  unfold txn.hasRevFilters at h
  simp only [decide_eq_false_iff_not, not_or, Classical.not_not] at h
  unfold kvFilterOk
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- The page arithmetic, over any lists: reading `R` with mvcc's limit for the page limit `L` (one
more for a positive limit below `MaxInt64`), then cutting at `L`, is the first `L` of `R`, and
`More` says some were left (`R` shorter than `2 ^ 62`). -/
theorem page_list {α β γ : Type} (R : List α) (g : α → β) (r : β → γ) (L : Int) (lim : Option Nat)
    (hn : R.length < 2 ^ 62)
    (hlim : lim = if 0 < L ∧ L < 2 ^ 63 - 1 then some (L.toNat + 1) else if 0 < L then some L.toNat else none) :
    ((if decide (0 < L ∧ L < ((takeLimit lim R).map g).length) = true then
        ((takeLimit lim R).map g).take L.toNat else (takeLimit lim R).map g).map r =
      takeLimit (if 0 < L then some L.toNat else none) (R.map (fun v => r (g v)))) ∧
    decide (0 < L ∧ L < ((takeLimit lim R).map g).length) = decide (0 < L ∧ L < R.length) := by
  subst hlim
  show (_ : List γ) = takeLimit _ (R.map (r ∘ g)) ∧ _
  by_cases hA : 0 < L ∧ L < 2 ^ 63 - 1
  · rw [if_pos hA, if_pos hA.1]
    have hl1 : ((takeLimit (some (L.toNat + 1)) R).map g).length = min (L.toNat + 1) R.length := by
      simp [takeLimit]
    rw [hl1]
    by_cases hlt : L < R.length
    · have hc1 : decide (0 < L ∧ L < ((min (L.toNat + 1) R.length : Nat) : Int)) = true := by
        simp only [decide_eq_true_eq]; omega
      have hc2 : decide (0 < L ∧ L < (R.length : Int)) = true := by
        simp only [decide_eq_true_eq]; omega
      rw [hc1, hc2, if_pos rfl]
      refine ⟨?_, rfl⟩
      simp only [takeLimit]
      rw [List.map_take, List.map_map, List.map_take, List.take_take]
      congr 1; omega
    · have hc1 : decide (0 < L ∧ L < ((min (L.toNat + 1) R.length : Nat) : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      have hc2 : decide (0 < L ∧ L < (R.length : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hc1, hc2]
      refine ⟨?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, takeLimit]
      rw [List.take_of_length_le (by omega), List.map_map, List.take_of_length_le (by simp; omega)]
  · rw [if_neg hA]
    by_cases hpos : 0 < L
    · have hbig : R.length ≤ L.toNat := by omega
      try simp only [if_pos hpos]
      have hc1 : decide (0 < L ∧ L < (((takeLimit (some L.toNat) R).map g).length : Int)) = false := by
        simp only [takeLimit, List.length_map, List.length_take, decide_eq_false_iff_not]; omega
      have hc2 : decide (0 < L ∧ L < (R.length : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hc1, hc2]
      refine ⟨?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, takeLimit]
      rw [List.take_of_length_le hbig, List.map_map, List.take_of_length_le (by simp; omega)]
    · try simp only [if_neg hpos]
      have hc1 : decide (0 < L ∧ L < (((takeLimit none R).map g).length : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      have hc2 : decide (0 < L ∧ L < (R.length : Int)) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hc1, hc2]
      refine ⟨?_, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, takeLimit]
      rw [List.map_map]

/-- `limitOf` of a limit, as `page_list` reads it. -/
theorem limitOf_eq (L : w64) : limitOf L = if 0 < sint.Z L then some (sint.Z L).toNat else none := rfl

/-- `limitOf` of the limit mvcc reads with for a page of an exact request. -/
theorem limitOf_read (L : w64) :
    limitOf (if 0 < sint.Z L ∧ sint.Z L < 2 ^ 63 - 1 then L + W64 1 else L) =
      if 0 < sint.Z L ∧ sint.Z L < 2 ^ 63 - 1 then some ((sint.Z L).toNat + 1)
      else if 0 < sint.Z L then some (sint.Z L).toNat else none := by
  by_cases hA : 0 < sint.Z L ∧ sint.Z L < 2 ^ 63 - 1
  · rw [if_pos hA, if_pos hA]
    have h : sint.Z (L + W64 1) = sint.Z L + 1 := by word
    unfold limitOf; rw [h, if_pos (by omega)]; congr 1; omega
  · rw [if_neg hA, if_neg hA]; rfl

/-- **A page of an exact request** (`exactOrd`, not count-only, fewer than `2 ^ 62` keys in its
range): its key-values are the first `limit` of its range's (all without a positive limit), and
`More` says a positive limit left some. -/
theorem srvRangeOk_exact (p : OpFull) (st : List EtcdKv) (kvs : List EtcdKv) (more : Bool)
    (hx : exactOrd p) (hco : p.base.countOnly = false) (hn : (rangeIn st p).length < 2 ^ 62)
    (h : txn.srvRangeOk p st kvs more) :
    kvs = takeLimit (limitOf p.base.limit) (streamKvs p st) ∧
      more = decide (0 < sint.Z p.base.limit ∧ sint.Z p.base.limit < ((rangeIn st p).length : Int)) := by
  obtain ⟨ht, ho, hf⟩ := hx
  obtain ⟨l, hs, hm, hk⟩ := h
  have heff : p.effSortOrder = W64 0 := by
    unfold OpFull.effSortOrder
    rcases ho with ho | ho
    · split
      · rfl
      · rw [if_neg (by rw [ht]; simp), ho]; split <;> rfl
    · split
      · rfl
      · rw [if_neg (by rw [ht]; simp), if_pos ⟨ht, ho⟩]
  have hl : l = txn.srvPre p st := hs.2.2.2 (by rw [heff]; decide) (by rw [heff]; decide)
  have hdef : txn.isDefaultOrd p.sortTarget (txn.rangeSortOrderOf p) = true := by
    unfold txn.rangeSortOrderOf txn.isDefaultOrd
    rw [if_neg (by rw [ht]; simp)]
    rcases ho with ho | ho <;> simp [ho, ht]
  have hlim : txn.rangeLimitOf p =
      (if 0 < sint.Z p.base.limit ∧ sint.Z p.base.limit < 2 ^ 63 - 1 then p.base.limit + W64 1
       else p.base.limit) := by
    unfold txn.rangeLimitOf
    have : (txn.isDefaultOrd p.sortTarget (txn.rangeSortOrderOf p) = false ∨ txn.hasRevFilters p = true) = False := by
      rw [hdef, hf]; simp
    simp only [this, ↓reduceIte]
  have hpre : txn.srvPre p st =
      (takeLimit (limitOf (txn.rangeLimitOf p)) (rangeIn st p)).map (txn.kvRead (txn.fastKeysOnly p)) := by
    unfold txn.srvPre
    rw [if_neg (by rw [hco]; simp)]
    exact List.filter_eq_self.2 (fun v _ => kvFilterOk_none p hf v)
  rw [hlim, limitOf_read] at hpre
  have H := page_list (rangeIn st p) (txn.kvRead (txn.fastKeysOnly p)) (txn.respKv p) (sint.Z p.base.limit) _ hn rfl
  rw [← hpre, ← hl] at H
  unfold txn.srvTrunc txn.srvMore at hk
  unfold txn.srvMore at hm
  refine ⟨?_, ?_⟩
  · rw [hk, H.1, limitOf_eq]; rfl
  · rw [hm, H.2]


/-- **A page of any request**: its keys are its range's, and `More` comes only after `limit ≥ 1` keys,
fewer than its range has. -/
theorem srvRangeOk_weak (p : OpFull) (st : List EtcdKv) (kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk p st kvs more) :
    (∀ v ∈ kvs, ∃ w ∈ rangeIn st p, v.key = w.key) ∧
      (more = true → 0 < sint.Z p.base.limit ∧ kvs.length = (sint.Z p.base.limit).toNat ∧
        (sint.Z p.base.limit).toNat < (rangeIn st p).length) := by
  obtain ⟨l, hs, hm, hk⟩ := h
  have hmem : ∀ v ∈ l, ∃ w ∈ rangeIn st p, v.key = w.key := by
    intro v hv
    have hv' := hs.1.mem_iff.1 hv
    unfold txn.srvPre at hv'
    split at hv'
    · simp at hv'
    · obtain ⟨hv', -⟩ := List.mem_filter.1 hv'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv'
      have hw' : w ∈ rangeIn st p := by
        unfold takeLimit at hw; split at hw
        · exact List.mem_of_mem_take hw
        · exact hw
      refine ⟨w, hw', ?_⟩
      unfold txn.kvRead; split <;> rfl
  have hlen : l.length ≤ (rangeIn st p).length := by
    rw [hs.1.length_eq]
    unfold txn.srvPre; split
    · simp
    · refine Nat.le_trans (List.length_filter_le _ _) ?_
      rw [List.length_map]
      unfold takeLimit; split
      · rw [List.length_take]; exact Nat.min_le_right _ _
      · exact Nat.le_refl _
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [hk] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have hu' : u ∈ l := by
      unfold txn.srvTrunc at hu; split at hu
      · exact List.mem_of_mem_take hu
      · exact hu
    obtain ⟨w, hw, he⟩ := hmem u hu'
    refine ⟨w, hw, ?_⟩
    rw [← he]; unfold txn.respKv; split <;> rfl
  · intro hmt
    rw [hmt] at hm
    unfold txn.srvMore at hm
    simp only [Bool.true_eq, decide_eq_true_eq] at hm
    refine ⟨hm.1, ?_, by omega⟩
    rw [hk]
    unfold txn.srvTrunc txn.srvMore
    rw [decide_eq_true hm]
    simp only [↓reduceIte, List.length_map, List.length_take]
    omega

/-- A state's keys are strictly increasing, so a range's too. -/
theorem rangeIn_sorted (log : Log) (r : Nat) (o : OpFull) :
    (rangeIn (stateAt log r) o).Pairwise etcdKvLess := by
  unfold stateAt
  exact (stateAfter_sorted _).filter _

/-- A single key's range (the range end `[]`) has at most one key-value. -/
theorem rangeIn_single_le (st : List EtcdKv) (hs : st.Pairwise etcdKvLess) (o : OpFull)
    (he : o.base.rangeEnd = []) : (rangeIn st o).length ≤ 1 := by
  have hp : (rangeIn st o).Pairwise etcdKvLess := hs.filter _
  have hk : ∀ v ∈ rangeIn st o, v.key = o.key := by
    intro v hv
    have := (List.mem_filter.1 hv).2
    unfold inRange at this
    simpa [he] using this
  generalize rangeIn st o = l at hp hk
  match l, hp, hk with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hp, hk =>
    exfalso
    have hab : etcdKvLess a b := List.rel_of_pairwise_cons hp (by simp)
    unfold etcdKvLess at hab
    rw [hk a (by simp), hk b (by simp)] at hab
    exact go.goStringLt_irrefl _ hab

/-- **More only for a range of several keys**: a page with `More` has a range end other than `[]`. -/
theorem more_rangeEnd (p : OpFull) (st : List EtcdKv) (hs : st.Pairwise etcdKvLess) (kvs : List EtcdKv)
    (h : txn.srvRangeOk p st kvs true) : p.base.rangeEnd ≠ [] := by
  intro he
  have h1 := rangeIn_single_le st hs p he
  have h2 := (srvRangeOk_weak p st kvs true h).2 rfl
  omega

/-- The keys of a strictly increasing list after the key of its `j`-th element are those after it. -/
theorem filter_after_sorted (l : List EtcdKv) (hp : l.Pairwise etcdKvLess) (j : Nat) (hj : j < l.length) :
    l.filter (fun v => decide (go.GoStringLt l[j].key v.key)) = l.drop (j + 1) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    have hpa := List.pairwise_cons.1 hp
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
      rw [List.filter_cons_of_neg (by simpa using go.goStringLt_irrefl a.key)]
      exact List.filter_eq_self.2 (fun v hv => decide_eq_true (hpa.1 v hv))
    | succ j =>
      simp only [List.getElem_cons_succ, List.drop_succ_cons]
      have hj' : j < l.length := by simp at hj; omega
      rw [List.filter_cons_of_neg]
      · exact ih hpa.2 j hj'
      · simp only [decide_eq_true_eq]
        intro hlt
        have := hpa.1 l[j] (List.getElem_mem hj')
        exact go.goStringLt_irrefl _ (go.goStringLt_trans hlt this)

/-- The key `k` is at or after the cursor `kc` when it is in a range from `kc`. -/
theorem inRange_ge (kc e k : GoString) (h : inRange kc e k = true) : go.GoStringLe kc k := by
  unfold inRange at h
  split at h
  · simp at h; subst h; exact go.goStringLe_refl _
  · split at h
    · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h
      exact (go.goStringLe_iff_not_lt _ _).2 h
    · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        decide_eq_false_iff_not, decide_eq_true_eq] at h
      exact (go.goStringLe_iff_not_lt _ _).2 h.1

/-- **The range after the key `lk`** (`lk ++ [0]`, `rangeStream`'s `nextKey`), for a cursor `kc ≤ lk`
and a range end other than `[]`: the keys of the range from `kc` after `lk`. -/
theorem inRange_next (kc lk e k : GoString) (he : e ≠ []) (hle : go.GoStringLe kc lk) :
    inRange (lk ++ [W8 0]) e k = (inRange kc e k && decide (go.GoStringLt lk k)) := by
  have hs : (!decide (go.GoStringLt k (lk ++ [W8 0]))) = decide (go.GoStringLt lk k) := by
    have e := go.goStringLt_succ_iff k lk
    have e2 := go.goStringLe_iff_not_lt k lk
    by_cases h : go.GoStringLt lk k
    · have : ¬ go.GoStringLt k (lk ++ [W8 0]) := fun h' => (e2.1 (e.1 h')) h
      rw [decide_eq_false this, decide_eq_true h]; rfl
    · have : go.GoStringLt k (lk ++ [W8 0]) := e.2 (e2.2 h)
      rw [decide_eq_true this, decide_eq_false h]; rfl
  have hkc : go.GoStringLt lk k → ¬ go.GoStringLt k kc := by
    intro h1 h2
    exact go.goStringLt_irrefl _ (go.goStringLt_of_le_of_lt hle (go.goStringLt_trans h1 h2))
  unfold inRange
  rw [if_neg he, if_neg he]
  split
  · rw [hs]
    by_cases h : go.GoStringLt lk k
    · simp [h, hkc h]
    · simp [h]
  · rw [hs]
    by_cases h : go.GoStringLt lk k
    · simp [h, hkc h]
    · simp [h]

/-- **The next page's range**: after a page whose last key-value is the `j`-th of the range from the
cursor (`j + 1` key-values read), the range from `lk ++ [0]` is the rest. -/
theorem rangeIn_next (st : List EtcdKv) (hs : st.Pairwise etcdKvLess) (p : OpFull) (j : Nat)
    (hj : j < (rangeIn st p).length) (he : p.base.rangeEnd ≠ []) (rev limit : w64) :
    rangeIn st (pageOp p ((rangeIn st p)[j].key ++ [W8 0]) rev limit) = (rangeIn st p).drop (j + 1) := by
  have hle : go.GoStringLe p.key (rangeIn st p)[j].key :=
    inRange_ge _ _ _ (List.mem_filter.1 (List.getElem_mem hj)).2
  rw [← filter_after_sorted (rangeIn st p) (hs.filter _) j hj]
  generalize (rangeIn st p)[j].key = lk at hle ⊢
  rw [rangeIn_eq st (pageOp p (lk ++ [W8 0]) rev limit), pageOp_key, pageOp_rangeEnd, rangeIn_eq st p,
    List.filter_filter]
  congr 1
  funext v
  rw [inRange_next p.key lk p.base.rangeEnd v.key he hle]
  cases inRange p.key p.base.rangeEnd v.key <;> cases decide (go.GoStringLt lk v.key) <;> rfl

/-- `stateAt` of a certified log's prefix, at a revision the prefix reaches. -/
theorem stateAt_prefix {L L' : Log} (h : L <+: L') {r : Nat} (hr : r < L.length) :
    stateAt L' r = stateAt L r := by
  unfold stateAt
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length (by omega)]

/-! ## The cursor of a range -/

/-- (I-R) **The cursor `kc` is the range's key or after it** (its range then of several keys): the
pages' keys stay in `o`'s range. -/
def cursorOk (o : OpFull) (kc : GoString) : Prop :=
  kc = o.key ∨ (o.base.rangeEnd ≠ [] ∧ go.GoStringLt o.key kc)

/-- A key in the range from a cursor is in `o`'s range, as the auth store reads it. -/
theorem cursorOk_inRange (o : OpFull) (kc k : GoString) (hc : cursorOk o kc)
    (h : inRange kc o.base.rangeEnd k = true) : auth.inRange o.key o.base.rangeEnd k := by
  have hge := inRange_ge _ _ _ h
  have hle : go.GoStringLe o.key k := by
    rcases hc with rfl | ⟨-, hlt⟩
    · exact hge
    · exact go.goStringLe_of_lt (go.goStringLt_of_lt_of_le hlt hge)
  unfold auth.inRange auth.isOpenEnded
  unfold inRange at h
  split
  · rename_i he
    simp only [he, ↓reduceIte, decide_eq_true_eq] at h
    rcases hc with rfl | ⟨hne, -⟩
    · exact h
    · exact absurd he hne
  · rename_i he
    rw [if_neg he] at h
    refine ⟨hle, ?_⟩
    split at h
    · left; assumption
    · right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2

/-- The next cursor, after a key at or after the cursor, in a range of several keys. -/
theorem cursorOk_next (o : OpFull) (kc lk : GoString) (hc : cursorOk o kc) (he : o.base.rangeEnd ≠ [])
    (hle : go.GoStringLe kc lk) : cursorOk o (lk ++ [W8 0]) := by
  right
  refine ⟨he, ?_⟩
  have h1 : go.GoStringLe o.key lk := by
    rcases hc with rfl | ⟨-, hlt⟩
    · exact hle
    · exact go.goStringLe_of_lt (go.goStringLt_of_lt_of_le hlt hle)
  exact go.goStringLt_of_le_of_lt h1 (go.goStringLt_append lk [W8 0] (by simp))

end rstream

end EtcdGrove
end Perennial
