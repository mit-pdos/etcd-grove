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

/-! ## One page of the stream -/

/-- A response's key-value has the key it was read with. -/
theorem key_resp (o : OpFull) (b : Bool) (v : EtcdKv) : (txn.respKv o (txn.kvRead b v)).key = v.key := by
  unfold txn.respKv txn.kvRead; split <;> split <;> rfl

/-- A page of a page is a page. -/
theorem pageOp_pageOp (o : OpFull) (k k' : GoString) (rev rev' lim lim' : w64) :
    pageOp (pageOp o k rev lim) k' rev' lim' = pageOp o k' rev' lim' := rfl

/-- The stream's key-values of a page whose range is the rest of `o`'s after `k`. -/
theorem streamKvs_rest (o : OpFull) (st : List EtcdKv) (kc : GoString) (R lp : w64) (k : Nat)
    (hpage : rangeIn st (pageOp o kc R lp) = (rangeIn st o).drop k) :
    streamKvs (pageOp o kc R lp) st = (streamKvs o st).drop k := by
  rw [streamKvs_page, hpage]; unfold streamKvs; rw [List.map_drop]

/-- (I-R) **The page limit's invariant**: a negative total limit is the first page's own (the whole
range in one page), else a positive page limit within what the total limit leaves. -/
def lpOk (o : OpFull) (k : Nat) (lp : w64) : Prop :=
  (sint.Z o.base.limit < 0 ∧ lp = o.base.limit ∧ k = 0) ∨
  (0 < sint.Z lp ∧ 0 ≤ sint.Z o.base.limit ∧ (0 < sint.Z o.base.limit → sint.Z lp ≤ sint.Z o.base.limit - k))

theorem streamLen_eq (o : OpFull) (st : List EtcdKv) :
    (streamLen o st : Int) =
      if 0 < sint.Z o.base.limit then min ((rangeIn st o).length : Int) (sint.Z o.base.limit)
      else (rangeIn st o).length := by
  unfold streamLen limitOf
  by_cases h : 0 < sint.Z o.base.limit
  · rw [if_pos h, if_pos h]; simp only [takeLimit, List.length_take]; omega
  · rw [if_neg h, if_neg h]; rfl

/-- **One page of an exact request** (I-R): its key-values are the stream's after `k`; without `More`
it is the last, ending at the stream's end, whose `More` is `false`; with `More` it has `lp` key-values,
the last when they reach the total limit (the stream's `More` then `true`), else ending before the
stream's end. -/
theorem page_exact (o : OpFull) (st : List EtcdKv) (hx : exactOrd o) (hco : o.base.countOnly = false)
    (hn : (rangeIn st o).length < 2 ^ 62) (kc : GoString) (R lp : w64) (k : Nat)
    (hpage : rangeIn st (pageOp o kc R lp) = (rangeIn st o).drop k)
    (hk : k < streamLen o st ∨ k = 0) (hlp : lpOk o k lp)
    (kvs : List EtcdKv) (more : Bool) (h : txn.srvRangeOk (pageOp o kc R lp) st kvs more) :
    kvs = ((streamKvs o st).drop k).take kvs.length ∧
    (more = false → k + kvs.length = streamLen o st ∧ txn.srvMore o (rangeIn st o) = false) ∧
    (more = true → 0 < sint.Z lp ∧ kvs.length = (sint.Z lp).toNat ∧
      k + kvs.length < (rangeIn st o).length ∧ 0 ≤ sint.Z o.base.limit ∧
      ((k + kvs.length : Nat) : Int) ≠ 0 ∧
      (0 < sint.Z o.base.limit → ((k + kvs.length : Nat) : Int) ≤ sint.Z o.base.limit) ∧
      (((k + kvs.length : Nat) : Int) = sint.Z o.base.limit →
        k + kvs.length = streamLen o st ∧ txn.srvMore o (rangeIn st o) = true) ∧
      (((k + kvs.length : Nat) : Int) ≠ sint.Z o.base.limit → k + kvs.length < streamLen o st)) := by
  have hlen : (rangeIn st (pageOp o kc R lp)).length = (rangeIn st o).length - k := by
    rw [hpage, List.length_drop]
  have hkn : k ≤ (rangeIn st o).length := by
    rcases hk with hk | hk
    · have := streamLen_eq o st; split at this <;> omega
    · omega
  obtain ⟨hkv, hm⟩ := srvRangeOk_exact (pageOp o kc R lp) st kvs more hx hco (by rw [hlen]; omega) h
  rw [streamKvs_rest o st kc R lp k hpage] at hkv
  rw [hlen, pageOp_limit] at hm
  rw [pageOp_limit] at hkv
  have hSL := streamLen_eq o st
  have hM : txn.srvMore o (rangeIn st o) =
      decide (0 < sint.Z o.base.limit ∧ sint.Z o.base.limit < ((rangeIn st o).length : Int)) := rfl
  generalize hS : streamKvs o st = S at hkv
  have hSn : S.length = (rangeIn st o).length := by rw [← hS]; unfold streamKvs; simp
  generalize (rangeIn st o).length = n at *
  have hdl : (S.drop k).length = n - k := by rw [List.length_drop]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hkv]; unfold takeLimit; split
    · rw [List.length_take, ← List.take_take, List.take_length]
    · rw [List.take_length]
  · intro hmf
    rw [hmf] at hm
    have hmn : ¬ (0 < sint.Z lp ∧ sint.Z lp < ((n - k : Nat) : Int)) := by
      intro hc; rw [decide_eq_true hc] at hm; cases hm
    have hall : kvs.length = n - k := by
      rw [hkv]; unfold limitOf
      by_cases hp : 0 < sint.Z lp
      · rw [if_pos hp]; simp only [takeLimit, List.length_take, hdl]; omega
      · rw [if_neg hp]; exact hdl
    rcases hlp with ⟨hL, rfl, rfl⟩ | ⟨hp, hL0, hL⟩
    · refine ⟨by split at hSL <;> omega, ?_⟩
      rw [hM]; simp only [decide_eq_false_iff_not]; omega
    · refine ⟨?_, ?_⟩
      · by_cases h1 : 0 < sint.Z o.base.limit
        · rw [if_pos h1] at hSL; have := hL h1; omega
        · rw [if_neg h1] at hSL; omega
      rw [hM]; simp only [decide_eq_false_iff_not]
      intro ⟨h1, h2⟩; have := hL h1; omega
  · intro hmt
    rw [hmt] at hm
    have hmy : 0 < sint.Z lp ∧ sint.Z lp < ((n - k : Nat) : Int) := by
      rcases Decidable.em (0 < sint.Z lp ∧ sint.Z lp < ((n - k : Nat) : Int)) with hc | hc
      · exact hc
      · rw [decide_eq_false hc] at hm; cases hm
    have hl : kvs.length = (sint.Z lp).toNat := by
      rw [hkv]; unfold takeLimit limitOf; rw [if_pos hmy.1, List.length_take, hdl]; omega
    rcases hlp with ⟨hL, hlpL, -⟩ | ⟨hp, hL0, hL⟩
    · subst hlpL; omega
    refine ⟨hp, hl, by omega, hL0, by omega, fun h1 => by have := hL h1; omega, ?_, ?_⟩
    · intro he
      refine ⟨by split at hSL <;> omega, ?_⟩
      rw [hM]; simp only [decide_eq_true_eq]; omega
    · intro hne
      split at hSL
      · rename_i h1; have := hL h1; omega
      · omega

/-- **The next page's range** (I-R): after a page with `More`, the range from its last key's successor
is the rest of `o`'s after the page. -/
theorem page_next (o : OpFull) (st : List EtcdKv) (hs : st.Pairwise etcdKvLess) (kc : GoString)
    (R lp : w64) (k : Nat) (hpage : rangeIn st (pageOp o kc R lp) = (rangeIn st o).drop k)
    (kvs : List EtcdKv) (h : txn.srvRangeOk (pageOp o kc R lp) st kvs true)
    (hkv : kvs = ((streamKvs o st).drop k).take kvs.length) (hne : kvs ≠ []) (R' lp' : w64) :
    ∀ v, kvs.getLast? = some v →
      rangeIn st (pageOp o (v.key ++ [W8 0]) R' lp') = (rangeIn st o).drop (k + kvs.length) := by
  intro v hv
  have he := more_rangeEnd _ st hs kvs h
  have hw := (srvRangeOk_weak _ st kvs true h).2 rfl
  have hj : kvs.length - 1 < (rangeIn st (pageOp o kc R lp)).length := by
    have := List.length_pos_iff.2 hne; omega
  have hpos := List.length_pos_iff.2 hne
  have hj2 : k + (kvs.length - 1) < (rangeIn st o).length := by
    have := hj; rw [hpage, List.length_drop] at this; omega
  have e1 : kvs[kvs.length - 1]? = (streamKvs o st)[k + (kvs.length - 1)]? := by
    generalize hm : kvs.length = m at hkv ⊢
    rw [hkv, List.getElem?_take, if_pos (by omega), List.getElem?_drop]
  have hvk : v.key = ((rangeIn st (pageOp o kc R lp))[kvs.length - 1]'hj).key := by
    rw [List.getLast?_eq_getElem?, e1] at hv
    unfold streamKvs at hv
    rw [List.getElem?_map, List.getElem?_eq_getElem hj2] at hv
    simp only [Option.map_some, Option.some.injEq] at hv
    rw [← hv, key_resp]
    simp only [hpage, List.getElem_drop]
  rw [hvk, ← pageOp_pageOp o kc _ R R' lp lp',
    rangeIn_next st hs (pageOp o kc R lp) (kvs.length - 1) hj he R' lp', hpage, List.drop_drop]
  congr 1; omega

/-- **Any page's key-values are in `o`'s range** (I-R), from a cursor (`cursorOk`); after one with
`More`, its last key's successor is a cursor, at or after the page's. -/
theorem page_cursor (o : OpFull) (st : List EtcdKv) (hs : st.Pairwise etcdKvLess) (kc : GoString)
    (hc : cursorOk o kc) (R lp : w64) (kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (pageOp o kc R lp) st kvs more) :
    (∀ v ∈ kvs, auth.inRange o.key o.base.rangeEnd v.key) ∧
    (more = true → kvs ≠ [] ∧ ∀ v ∈ kvs, cursorOk o (v.key ++ [W8 0])) := by
  have hw := srvRangeOk_weak _ st kvs more h
  have hin : ∀ v ∈ kvs, inRange kc o.base.rangeEnd v.key = true := by
    intro v hv
    obtain ⟨w, hw', he⟩ := hw.1 v hv
    rw [he]; exact (List.mem_filter.1 hw').2
  refine ⟨fun v hv => cursorOk_inRange o kc v.key hc (hin v hv), fun hm => ?_⟩
  obtain ⟨h0, hl, -⟩ := hw.2 hm
  subst hm
  have he := more_rangeEnd _ st hs kvs h
  refine ⟨fun hn => by rw [hn] at hl; simp at hl; omega, fun v hv => ?_⟩
  exact cursorOk_next o kc v.key hc he (inRange_ge _ _ _ (hin v hv))

/-! ## The loop's values -/

/-- (I-R) `rangeStream`'s `totalLimit`: the request's limit, `MaxInt64` for none. -/
def totalLim (o : OpFull) : w64 :=
  if o.base.limit = W64 0 then W64 (2 ^ 63 - 1) else o.base.limit

/-- (I-R) The first page's limit: `initialStreamChunkLimit`, at most `totalLimit`. -/
def lp0 (o : OpFull) : w64 :=
  if sint.Z (totalLim o) < 10 then totalLim o else W64 10

/-- (I-R) The revision the pages after the first read at: the first read's header revision for a
request at revision `0` (`r.Revision = headerRev`), else the request's. -/
def rpin (o : OpFull) (sv : RangeRead) : w64 :=
  if o.base.rev = W64 0 then sv.hdr else o.base.rev

theorem lpOk_lp0 (o : OpFull) : lpOk o 0 (lp0 o) := by
  unfold lpOk lp0 totalLim
  by_cases h0 : o.base.limit = W64 0
  · rw [if_pos h0, h0]
    have : ¬ sint.Z (W64 (2 ^ 63 - 1)) < 10 := by decide
    rw [if_neg this]; right; exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩
  · rw [if_neg h0]
    have hz : sint.Z o.base.limit ≠ 0 := fun h => h0 (by word)
    by_cases hl : sint.Z o.base.limit < 10
    · rw [if_pos hl]
      by_cases hn : sint.Z o.base.limit < 0
      · left; exact ⟨hn, rfl, rfl⟩
      · right; exact ⟨by omega, by omega, fun _ => by omega⟩
    · rw [if_neg hl]
      have : sint.Z (W64 10) = 10 := by decide
      right; exact ⟨by omega, by omega, fun _ => by omega⟩

/-- **A pinned page reads the first page's state** (I-R): at a revision `≥ 0`, the pages after the
first read at `rpin` (the first read's revision) of a log extending the first read's, which is the
first read's state. -/
theorem read_pinned (o : OpFull) (sv : RangeRead) (L' : mvcc.Log) (hpre : sv.log <+: L')
    (hlen : 2 ≤ sv.log.length) (hlen' : L'.length + 3 ≤ 2 ^ 63)
    (hle : sint.Z o.base.rev ≤ sint.Z sv.hdr)
    (hrv : sv.rv = sint.nat (mvcc.rangeRev sv.hdr o.base.rev)) (h0 : 0 ≤ sint.Z o.base.rev) :
    mvcc.stateAt L' (sint.nat (mvcc.rangeRev (W64 ((L'.length : Int) - 1)) (rpin o sv))) = sv.st := by
  have hsl := hpre.length_le
  have hh : sint.Z sv.hdr = (sv.log.length : Int) - 1 := by unfold RangeRead.hdr; word
  have hL' : sint.Z (W64 ((L'.length : Int) - 1)) = (L'.length : Int) - 1 := by word
  have hR : sint.nat (mvcc.rangeRev (W64 ((L'.length : Int) - 1)) (rpin o sv)) = sv.rv ∧
      sv.rv < sv.log.length := by
    by_cases hz : o.base.rev = W64 0
    · have e1 : rpin o sv = sv.hdr := by unfold rpin; rw [if_pos hz]
      have e2 : mvcc.rangeRev (W64 ((L'.length : Int) - 1)) sv.hdr = sv.hdr := by
        unfold mvcc.rangeRev; rw [if_neg (by omega)]
      have e3 : mvcc.rangeRev sv.hdr o.base.rev = sv.hdr := by
        unfold mvcc.rangeRev; rw [if_pos (by rw [hz]; decide)]
      rw [e1, e2, hrv, e3]; exact ⟨rfl, by unfold sint.nat; word⟩
    · have hp : 0 < sint.Z o.base.rev := by
        have : sint.Z o.base.rev ≠ 0 := fun h => hz (by word)
        omega
      have e1 : rpin o sv = o.base.rev := by unfold rpin; rw [if_neg hz]
      have e2 : mvcc.rangeRev (W64 ((L'.length : Int) - 1)) o.base.rev = o.base.rev := by
        unfold mvcc.rangeRev; rw [if_neg (by omega)]
      have e3 : mvcc.rangeRev sv.hdr o.base.rev = o.base.rev := by
        unfold mvcc.rangeRev; rw [if_neg (by omega)]
      rw [e1, e2, hrv, e3]; exact ⟨rfl, by unfold sint.nat; word⟩
  rw [hR.1]
  unfold RangeRead.st
  exact stateAt_prefix hpre hR.2

/-- **The total limit reached** (I-R): for an exact page with `More` after `k` key-values (fewer than
`2 ^ 62`, a limit `≥ 0`), `count == totalLimit` is `k` reaching the limit. -/
theorem done_iff (o : OpFull) (k : Nat) (hk : k < 2 ^ 62) (hk0 : (k : Int) ≠ 0)
    (hL : 0 ≤ sint.Z o.base.limit) :
    (W64 (k : Int) = totalLim o) ↔ ((k : Int) = sint.Z o.base.limit) := by
  unfold totalLim
  by_cases h0 : o.base.limit = W64 0
  · rw [if_pos h0, h0]
    constructor
    · intro h; exfalso; have := congrArg sint.Z h; rw [show sint.Z (W64 (2 ^ 63 - 1)) = 2 ^ 63 - 1 by decide] at this; word
    · intro h; exfalso; have : sint.Z (W64 0) = 0 := by decide
      omega
  · rw [if_neg h0]
    constructor
    · intro h; rw [← h]; word
    · intro h; word

/-- **The next page limit** (I-R): after a page with `More` that did not reach the total limit, the
next limit `min(adjustChunkLimit(..), totalLimit - count)` is within what the total limit leaves. -/
theorem lpOk_next (o : OpFull) (k : Nat) (hk : k < 2 ^ 62) (hL : 0 ≤ sint.Z o.base.limit)
    (hkL : 0 < sint.Z o.base.limit → (k : Int) ≤ sint.Z o.base.limit)
    (hne : W64 (k : Int) ≠ totalLim o) (adj : w64) (ha : 1 ≤ sint.Z adj) :
    lpOk o k (if sint.Z adj < sint.Z (totalLim o - W64 (k : Int)) then adj else totalLim o - W64 (k : Int)) := by
  right
  unfold totalLim at *
  by_cases h0 : o.base.limit = W64 0
  · rw [if_pos h0] at *
    have h1 : sint.Z (W64 (2 ^ 63 - 1) - W64 (k : Int)) = 2 ^ 63 - 1 - k := by word
    refine ⟨?_, hL, fun h => by rw [h0] at h; exact absurd h (by decide)⟩
    split <;> omega
  · rw [if_neg h0] at *
    have hkl : (k : Int) < sint.Z o.base.limit := by
      have hp : 0 < sint.Z o.base.limit := by
        have : sint.Z o.base.limit ≠ 0 := fun h => h0 (by word)
        omega
      have := hkL hp
      rcases Int.lt_or_eq_of_le this with h | h
      · exact h
      · exact absurd (by rw [h]; word) hne
    have h1 : sint.Z (o.base.limit - W64 (k : Int)) = sint.Z o.base.limit - k := by word
    refine ⟨?_, hL, fun _ => ?_⟩
    · split <;> omega
    · split <;> omega

/-! ## The loop's steps -/

/-- (I-R) **The page facts at the cursor**: the page at the key `kc`, revision `R` and limit `lp`, after
`k` key-values, reads the rest of `o`'s range after `k`; `k` is before the stream's end (or `0`), and
`lp` within the total limit (`lpOk`). -/
def pageAt (o : OpFull) (st : List EtcdKv) (kc : GoString) (R lp : w64) (k : Nat) : Prop :=
  rangeIn st (pageOp o kc R lp) = (rangeIn st o).drop k ∧ (k < streamLen o st ∨ k = 0) ∧ lpOk o k lp

/-- The first page's facts. -/
theorem pageAt_first (o : OpFull) (st : List EtcdKv) (R : w64) : pageAt o st o.key R (lp0 o) 0 :=
  ⟨by rw [List.drop_zero]; exact rangeIn_congr _ _ _ rfl rfl, Or.inr rfl, lpOk_lp0 o⟩

/-- A state is sorted by key. -/
theorem stateAt_sorted' (log : Log) (r : Nat) : (stateAt log r).Pairwise etcdKvLess := by
  unfold stateAt; exact stateAfter_sorted _

/-- A read's state is sorted by key. -/
theorem st_sorted (sv : RangeRead) : sv.st.Pairwise etcdKvLess := by
  unfold RangeRead.st stateAt; exact stateAfter_sorted _

/-- The count `withTotalCount` gives a request that is not count-only: its range's length. -/
theorem srvCount_true (o : OpFull) (st : List EtcdKv) (hco : o.base.countOnly = false) :
    txn.srvCount o st true = W64 ((rangeIn st o).length : Int) := by
  unfold txn.srvCount
  rw [if_neg (by rw [hco]; decide)]
  congr 2
  cases limitOf (txn.rangeLimitOf o) <;> rfl

/-- **The last chunk, the range ended** (I-R): a page without `More`. -/
theorem chunk_nomore (o : OpFull) (sv : RangeRead) (hx : rangeExact o sv)
    (hco : o.base.countOnly = false) (kc : GoString) (R lp : w64) (k : Nat)
    (hp : pageAt o sv.st kc R lp k) (kvs : List EtcdKv)
    (h : txn.srvRangeOk (pageOp o kc R lp) sv.st kvs false) :
    rangeChunkAt o sv k ⟨kvs, some (sv.hdr, W64 ((k + kvs.length : Nat) : Int), false)⟩ := by
  obtain ⟨h1, h2, -⟩ := page_exact o sv.st hx.1 hco hx.2.2 kc R lp k hp.1 hp.2.1 hp.2.2 kvs false h
  obtain ⟨h3, h4⟩ := h2 rfl
  have h4' := h4
  have hsl := streamLen_eq o sv.st
  have h5 : k + kvs.length = (rangeIn sv.st o).length := by
    unfold txn.srvMore at h4'
    simp only [decide_eq_false_iff_not, not_and, Int.not_lt] at h4'
    rw [h3]
    split at hsl
    · rename_i hpos; have := h4' hpos; omega
    · omega
  unfold rangeChunkAt
  rw [if_neg (by rw [hco]; decide)]
  exact ⟨h1, h3, rfl, by rw [srvCount_true o _ hco, h5], h4.symm⟩

/-- **The last chunk, the total limit reached** (I-R): a page with `More` whose count reaches the
total limit; the count adds the rest of the range (`txn.Count` from the next key). -/
theorem chunk_more_done (o : OpFull) (sv : RangeRead) (hx : rangeExact o sv)
    (hco : o.base.countOnly = false) (kc : GoString) (R lp : w64) (k : Nat)
    (hp : pageAt o sv.st kc R lp k) (kvs : List EtcdKv)
    (h : txn.srvRangeOk (pageOp o kc R lp) sv.st kvs true)
    (hd : W64 ((k + kvs.length : Nat) : Int) = totalLim o) (v : EtcdKv) (hv : kvs.getLast? = some v)
    (Rc : w64) :
    rangeChunkAt o sv k ⟨kvs, some (sv.hdr, W64 ((k + kvs.length : Nat) : Int) +
      W64 ((rangeIn sv.st (txn.countOp (v.key ++ [W8 0]) o.base.rangeEnd Rc)).length : Int), true)⟩ := by
  obtain ⟨h1, -, h2⟩ := page_exact o sv.st hx.1 hco hx.2.2 kc R lp k hp.1 hp.2.1 hp.2.2 kvs true h
  obtain ⟨hlp, hlen, hlt, hL, hne0, hle, hdone, -⟩ := h2 rfl
  have hk : k + kvs.length < 2 ^ 62 := by have := hx.2.2; omega
  have heq := (done_iff o (k + kvs.length) hk hne0 hL).1 hd
  obtain ⟨h3, h4⟩ := hdone heq
  have hne : kvs ≠ [] := by intro hn; rw [hn] at hlen; simp at hlen; omega
  have hnx := page_next o sv.st (st_sorted sv) kc R lp k hp.1 kvs h h1 hne Rc (W64 0) v hv
  have hc : rangeIn sv.st (txn.countOp (v.key ++ [W8 0]) o.base.rangeEnd Rc) =
      rangeIn sv.st (pageOp o (v.key ++ [W8 0]) Rc (W64 0)) := rangeIn_congr _ _ _ rfl rfl
  rw [hc, hnx, List.length_drop]
  unfold rangeChunkAt
  rw [if_neg (by rw [hco]; decide)]
  refine ⟨h1, h3, rfl, ?_, h4.symm⟩
  rw [srvCount_true o _ hco, ← BitVec.ofInt_add]
  congr 1
  omega

/-- **A chunk before the last** (I-R): a page with `More` whose count does not reach the total limit;
the next page, from its last key's successor at the next limit, has the page facts. -/
theorem chunk_more_mid (o : OpFull) (sv : RangeRead) (hx : rangeExact o sv)
    (hco : o.base.countOnly = false) (kc : GoString) (R lp : w64) (k : Nat)
    (hp : pageAt o sv.st kc R lp k) (kvs : List EtcdKv)
    (h : txn.srvRangeOk (pageOp o kc R lp) sv.st kvs true)
    (hd : W64 ((k + kvs.length : Nat) : Int) ≠ totalLim o) :
    rangeChunkAt o sv k ⟨kvs, none⟩ ∧ 0 < sint.Z lp ∧ sint.Z lp < 2 ^ 62 ∧
    ∀ v, kvs.getLast? = some v → ∀ (R' adj : w64), 1 ≤ sint.Z adj →
      pageAt o sv.st (v.key ++ [W8 0]) R'
        (if sint.Z adj < sint.Z (totalLim o - W64 ((k + kvs.length : Nat) : Int)) then adj
          else totalLim o - W64 ((k + kvs.length : Nat) : Int)) (k + kvs.length) := by
  obtain ⟨h1, -, h2⟩ := page_exact o sv.st hx.1 hco hx.2.2 kc R lp k hp.1 hp.2.1 hp.2.2 kvs true h
  obtain ⟨hlp, hlen, hlt, hL, hne0, hle, -, hnd⟩ := h2 rfl
  have hk : k + kvs.length < 2 ^ 62 := by have := hx.2.2; omega
  have hneq : ((k + kvs.length : Nat) : Int) ≠ sint.Z o.base.limit :=
    fun e => hd ((done_iff o (k + kvs.length) hk hne0 hL).2 e)
  have h3 := hnd hneq
  have hne : kvs ≠ [] := by intro hn; rw [hn] at hlen; simp at hlen; omega
  refine ⟨?_, hlp, by omega, ?_⟩
  · unfold rangeChunkAt
    rw [if_neg (by rw [hco]; decide)]
    exact ⟨h1, h3⟩
  · intro v hv R' adj ha
    exact ⟨page_next o sv.st (st_sorted sv) kc R lp k hp.1 kvs h h1 hne R' _ v hv, Or.inl h3,
      lpOk_next o _ hk hL hle hd adj ha⟩

/-- A page's keys are the state's, at most `n` bytes when its log's puts are. -/
theorem page_keys (p : OpFull) (log : Log) (r : Nat) (n : Nat) (hk : LogPutsLe n log)
    (kvs : List EtcdKv) (more : Bool) (h : txn.srvRangeOk p (stateAt log r) kvs more) :
    ∀ v ∈ kvs, v.key.length ≤ n := by
  intro v hv
  obtain ⟨w, hw, he⟩ := (srvRangeOk_weak p _ kvs more h).1 v hv
  rw [he]
  exact stateAt_keys hk r w (List.mem_filter.1 hw).1

end rstream

end EtcdGrove
end Perennial
