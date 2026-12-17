/- Lean-first (no Rocq counterpart). DRAFT (defrag-hash phase 2, branch `defrag-proof/2026-12-17`):
vocabulary only, used by no spec or proof yet.

# mvcc's key-value hash as a pure function of the history

The defragmentation and hash-check target (#92, `notes/defrag-proof/plan.md`) needs `HashKV`'s answer
stated: two members' answers at the same revision and compaction revision agree. This module is the
vocabulary of that statement, pure (no Iris).

* `hashWrites c r K filt e`: whether `kvHasher.WriteKeyValue` (`hash.go:60-90`), on a hasher at
  compaction revision `c`, revision `r`, keep set `K` and filter flag `filt` (`exactKeep || len(keep) >
  0`), hashes the bucket entry `e`: its main revision at most `r`; at or below `c` only if `K` holds it
  (when the filter is on); not a tombstone at exactly `c`.
* `kvHashOf c r K filt ents`: the CRC-32C (`hash/crc32`'s Castagnoli table, `crc32c`, proved of the
  translated package: no new trust) of the bucket's name followed by each hashed entry's key and value,
  in the walk's order: what `unsafeHashByRev` returns as `Hash` over a walk of `ents`.
* `hashOfLog L c r`: `store.hashByRev`'s answer as a function of the history `L` (`mvcc.Log`, the
  member's `MvccState.log`, `kvModel γk A` at its applied prefix `A`) and the compaction revision `c`
  (`MvccState.crev`, `crevOf γk A`): its keep set is `Keep(r)`, or `Keep(c)` when that is empty and `c >
  0` (`exactKeep`, etcd-io/etcd#22515, the fork's `319645612`), over the canonical, uncompacted entries
  `logEnts L 0 L.length`.
* `compactHashOf L prev r`: the hash `scheduleCompaction(r, prev)` stores (the fork's `3677461a6`), over
  the bucket as its pass walks it: the history's entries but those the compaction at `prev` deleted (`cutEntsAt L prev`: the
  previous compaction finished, which `compact` checks before it stores, `prevCompactionCompleted`).

The laws (`abbrev … .law : Prop`, stated, not proved; each a phase-3 obligation, pure):

* `hashCut.law`: the hash does not depend on how far a compaction at `c` has gone (any `entsCutAt L c`
  cut hashes as the canonical entries). This is what makes a member's answer a function of `(L, c)`.
* `hashPrefix.law`: the hash at `r` depends only on the history up to `r` (a longer history, the same
  answer): two members at different applied prefixes agree at a revision both have.
* `storedFresh.law`: a stored compaction hash equals the fresh hash at the same `(r, prev)` (a member
  that has not applied the compaction at `r` computes `hashOfLog L prev r`). False before the fork's
  `3677461a6` (`issues/etcd-hashkv-stored-compaction-hash-differs.md`); now a corollary of `hashCut.law`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CutDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactIdx
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvIndexRestore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Spec.hash.crc32.Model

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Classical

/-- **The hasher writes the entry `e`** (`kvHasher.WriteKeyValue`, `hash.go:60-90`, at compaction
revision `c`, revision `r`, keep set `K`, filter `filt = exactKeep || len(keep) > 0`): `e`'s revision is
below `Revision{Main: r + 1}`; one with a main at or below `c` only if `K` holds it, when the filter is
on; not a tombstone at exactly `c`. -/
def hashWrites (c r : Int) (K : Rev → Prop) (filt : Bool) (e : KvEnt) : Prop :=
  sint.Z e.rev.main ≤ r ∧ (sint.Z e.rev.main ≤ c → filt = true → K e.rev) ∧
    ¬ (sint.Z e.rev.main = c ∧ e.tomb = true)

/-- **The bytes the hasher digests** over a walk of `ents`: the `Key` bucket's name, then each
written entry's key and value, in the walk's order. -/
def hashInput (c r : Int) (K : Rev → Prop) (filt : Bool) (ents : List KvEnt) : List w8 :=
  mvcc.keyName ++ ((ents.filter (fun e => decide (hashWrites c r K filt e))).map
    (fun e => e.pair.1 ++ e.pair.2)).flatten

/-- **The hash of a walk of `ents`** (`unsafeHashByRev`'s `Hash`; `crc32.New(MakeTable(Castagnoli))`
starts at `0`, `Sum32` returns the running CRC). -/
def kvHashOf (c r : Int) (K : Rev → Prop) (filt : Bool) (ents : List KvEnt) : w32 :=
  _root_.Perennial.hash.crc32.crc32c 0#32 (hashInput c r K filt ents)

/-- `treeIndex.Keep(rev)` of the history `L` (`keepOfIs`'s set), as a predicate. -/
def keepRevAt (L : Log) (rev : Int) (x : Rev) : Prop :=
  ∃ k, kiKeep (W64 rev) (kiOfKey (evsOf L) k) = some x

/-- **`store.hashByRev`'s keep set** at compaction revision `c` and revision `r`
(`kvstore.go:186-197`): `Keep(r)`, or `Keep(c)` when `Keep(r)` is empty and `c > 0`. -/
def hashKeep (L : Log) (c r : Int) : Rev → Prop :=
  fun x => if (∃ y, keepRevAt L r y) then keepRevAt L r x else keepRevAt L c x

/-- **`store.hashByRev`'s filter flag** (`exactKeep || len(keep) > 0`). -/
def hashFilt (L : Log) (c r : Int) : Bool :=
  decide (∃ y, keepRevAt L r y) || decide (0 < c)

/-- **A member's hash at revision `r`** of the history `L` at compaction revision `c`, over the
canonical entries (no compaction applied to the bucket). -/
def hashOfLog (L : Log) (c r : Int) : w32 :=
  kvHashOf c r (hashKeep L c r) (hashFilt L c r) (logEnts L 0 L.length)

/-- The bucket's entries once the compaction at `c` finished: the history's, but those it deletes
(`KeyDel`). -/
def cutEntsAt (L : Log) (c : Int) : List KvEnt :=
  (logEnts L 0 L.length).filter (fun e => decide (¬ KeyDel L c (revBytes e.rev e.tomb)))

/-- **The hash `scheduleCompaction(r, prev)` stores** (`kvstore_compaction.go`, the fork's `3677461a6`):
`hashByRev`'s keep set and filter at `(r, prev)` (`Keep(r)` taken before the index is compacted, or
`Keep(prev)` with `exactKeep` when it is empty), over the bucket with the compaction at `prev` finished.
(Until `3677461a6` the keep set was `Compact(r)`'s, `keepAt L r`, which made `storedFresh.law` false:
`issues/etcd-hashkv-stored-compaction-hash-differs.md`.) -/
def compactHashOf (L : Log) (prev r : Int) : w32 :=
  kvHashOf prev r (hashKeep L prev r) (hashFilt L prev r) (cutEntsAt L prev)

/-! ## The laws (phase 3; stated, not proved) -/

/-- **The hash does not see the compaction's progress**: every cut a compaction at `c` can leave
(`entsCutAt`) hashes, at any revision `r` from `c` to the history's last, as the canonical entries. -/
abbrev hashCut.law : Prop :=
  ∀ (L : Log) (c r : Int) (ents : List KvEnt), LogWf L → LogB L → -1 ≤ c → c ≤ r → r < L.length →
    entsCutAt L c ents →
    kvHashOf c r (hashKeep L c r) (hashFilt L c r) ents = hashOfLog L c r

/-- **The hash at `r` depends on the history up to `r`**: a longer history (more revisions applied
later) gives the same hash at `r`. -/
abbrev hashPrefix.law : Prop :=
  ∀ (L L' : Log) (c r : Int), LogB (L ++ L') → -1 ≤ c → c ≤ r → r < L.length →
    hashOfLog (L ++ L') c r = hashOfLog L c r

/-- **A stored compaction hash is the fresh one**: the hash `scheduleCompaction(r, prev)` stores equals
the hash a member computes at revision `r` with compaction revision `prev` (`HashByRev` answers with the
first where it has it, with the second elsewhere). At the fork's `3677461a6` both hash with the same keep
set, so this is `hashCut.law` at the finished cut (`cutEntsAt L prev` is an `entsCutAt L prev` cut);
false before it (`issues/etcd-hashkv-stored-compaction-hash-differs.md`). -/
abbrev storedFresh.law : Prop :=
  ∀ (L : Log) (prev r : Int), LogWf L → LogWf' L → LogB L → -1 ≤ prev → prev < r → r < L.length →
    compactHashOf L prev r = hashOfLog L prev r

/-! ## `hashPrefix.law` -/

/-- The events of a longer log: the shorter log's, then events of its later revisions. -/
theorem evsOf_append_later (L L' : Log) :
    ∃ R, evsOf (L ++ L') = evsOf L ++ R ∧
      ∀ e ∈ R, ∃ m : Nat, L.length ≤ m ∧ m < (L ++ L').length ∧ e.rev.main = W64 m := by
  refine ⟨((L'.zipIdx L.length).map fun p => evsOfRev p.2 p.1).flatten, ?_, ?_⟩
  · unfold evsOf
    rw [List.zipIdx_append, List.map_append, List.flatten_append]
    simp
  · intro e he
    simp only [List.mem_flatten, List.mem_map] at he
    obtain ⟨_, ⟨⟨x, i⟩, hp, rfl⟩, he⟩ := he
    unfold evsOfRev at he
    simp only [List.mem_map] at he
    obtain ⟨q, -, rfl⟩ := he
    have := List.mem_zipIdx hp
    refine ⟨i, this.1, ?_, rfl⟩
    simp only [List.length_append]; omega

/-- **`Keep` at `r` of a longer log** is the shorter log's, for `r` below its length. -/
theorem keepOf_append (L L' : Log) (r : Int) (hb : LogB (L ++ L')) (h1 : -1 ≤ r)
    (hr : r < L.length) : keepRevAt (L ++ L') r = keepRevAt L r := by
  obtain ⟨R, hR, hlater⟩ := evsOf_append_later L L'
  funext x
  unfold keepRevAt
  have hk : ∀ k, kiKeep (W64 r) (kiOfKey (evsOf (L ++ L')) k) = kiKeep (W64 r) (kiOfKey (evsOf L) k) := by
    intro k
    rw [hR, kiOfKey_eq_kiFold, kiFold_append, ← kiOfKey_eq_kiFold]
    apply kiKeep_fold _ k _ _ (kiOfKey_struct k _).1
    intro e he
    obtain ⟨m, hm1, hm2, hm⟩ := hlater e he
    rw [hm]
    have := hb.1
    word
  simp only [hk]

/-- The entries of a longer log: the shorter log's, then entries of its later revisions. -/
theorem logEnts_append_later (L L' : Log) (hb : LogB (L ++ L')) :
    ∃ X, logEnts (L ++ L') 0 (L ++ L').length = logEnts L 0 L.length ++ X ∧
      ∀ e ∈ X, (L.length : Int) ≤ sint.Z e.rev.main := by
  refine ⟨((List.range' L.length L'.length).map fun m =>
    entsOfRev m (stateAt (L ++ L') (m - 1)) ((L ++ L').getD m [])).flatten, ?_, ?_⟩
  · unfold logEnts
    simp only [Nat.sub_zero, List.length_append]
    rw [← List.range'_append (s := 0) (m := L.length) (n := L'.length) (step := 1)]
    simp only [Nat.zero_add, Nat.one_mul, List.map_append, List.flatten_append]
    congr 1
    congr 1
    apply List.map_congr_left
    intro m hm
    have hm' : m < L.length := by simp [List.mem_range'] at hm; omega
    have hs : stateAt (L ++ L') (m - 1) = stateAt L (m - 1) := by
      unfold stateAt
      rw [List.take_append_of_le_length (by omega)]
    have hg : (L ++ L').getD m [] = L.getD m [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm']
    rw [hs, hg]
  · intro e he
    simp only [List.mem_flatten, List.mem_map] at he
    obtain ⟨_, ⟨m, hm, rfl⟩, he⟩ := he
    simp only [List.mem_range'] at hm
    unfold entsOfRev at he
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at he
    obtain ⟨p, -, kv, -, rfl⟩ := he
    have := hb.1
    simp only [List.length_append] at this
    show (L.length : Int) ≤ sint.Z (W64 m)
    word

/-- The hasher writes no entry above its revision. -/
theorem filter_hashWrites_above (c r : Int) (K : Rev → Prop) (f : Bool) (X : List KvEnt)
    (hX : ∀ e ∈ X, r < sint.Z e.rev.main) :
    X.filter (fun e => decide (hashWrites c r K f e)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he
  have := hX e he
  simp only [decide_eq_true_eq, hashWrites, not_and]
  intro h
  exact absurd h (by omega)

theorem hashPrefix_holds : hashPrefix.law := by
  intro L L' c r hb hc hcr hr
  obtain ⟨X, hX, hlater⟩ := logEnts_append_later L L' hb
  have hkr := keepOf_append L L' r hb (by omega) hr
  have hkc := keepOf_append L L' c hb hc (by omega)
  unfold hashOfLog kvHashOf hashInput
  have hK : hashKeep (L ++ L') c r = hashKeep L c r := by
    unfold hashKeep; rw [hkr, hkc]
  have hF : hashFilt (L ++ L') c r = hashFilt L c r := by
    unfold hashFilt; rw [hkr]
  rw [hK, hF, hX, List.filter_append,
    filter_hashWrites_above c r _ _ X (fun e he => by have := hlater e he; omega), List.append_nil]

/-! ## `hashCut.law`, from one fact of the key index -/

/-- **The key index's fact `hashCut.law` rests on** (stated, not proved yet; tested in Go, a
randomized differential test of a store mid-compaction against one that finished, 300 histories with
deletes and re-creations in one revision, at the fork's `3677461a6`): `keep` at `r` chooses, at or
below `c ≤ r`, only what compaction at `c` keeps. -/
abbrev kiKeepAvail.law : Prop :=
  ∀ (L : Log) (k : GoString) (r c : w64) (x : Rev), LogB L → sint.Z c ≤ sint.Z r →
    sint.Z x.main ≤ sint.Z c → kiKeep r (kiOfKey (evsOf L) k) = some x →
    kiAvail c (kiOfKey (evsOf L) k) = some x

/-! ### `kiKeepAvail.law` -/

/-- The first revision of a generation is at or below every one of its revisions, main-wise. -/
theorem head_main_le {revs : List Rev} (hs : revs.Pairwise Rev.lt) {x : Rev} (hx : x ∈ revs) :
    sint.Z (revs.headD Rev.zero).main ≤ sint.Z x.main := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hpos : 0 < revs.length := by omega
  have := sorted_main_le hs (Nat.zero_le j) hj
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
  exact this

/-- **`keep` at `r` chooses, at or below `c ≤ r`, only what compaction at `c` keeps**, on a sorted key
index (`KiS`). -/
theorem kiKeep_avail {ki : KeyIndex} (hs : KiS ki) (r c : w64) (x : Rev)
    (hcr : sint.Z c ≤ sint.Z r) (hxc : sint.Z x.main ≤ sint.Z c) (h : kiKeep r ki = some x) :
    kiAvail c ki = some x := by
  have hne := hs.wf.ne
  rw [kiKeep_keepOf] at h
  generalize hgi : compactGenIdx r ki.gens = gi at h
  have hgil : gi < ki.gens.length := by rw [← hgi]; exact compactGenIdx_lt r ki.gens hne
  generalize hg : ki.gens.getD gi Gen.empty = g at h
  unfold keepOf at h
  -- the walk at `r` stops at `x`, the last revision with main at or below `r`
  obtain ⟨j, hj, hjx, hjall⟩ : ∃ (j : Nat) (hj : j < g.revs.length), g.revs[j] = x ∧
      ∀ (k : Nat) (hk : k < g.revs.length), j < k → sint.Z r < sint.Z g.revs[k].main := by
    rcases genWalk_pAbove_spec g.revs r with ⟨hw, -⟩ | ⟨j, hj, hw, -, hall⟩
    · simp only [hw, ↓reduceIte] at h; cases h
    · refine ⟨j, hj, ?_, hall⟩
      simp only [hw] at h
      split at h
      · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq] at h
          rw [← h]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hxg : x ∈ g.revs := hjx ▸ List.getElem_mem hj
  have hxgi : x ∈ (ki.gens.getD gi Gen.empty).revs := by rw [hg]; exact hxg
  -- compaction at `c` stops at the same generation
  have hle : compactGenIdx c ki.gens ≤ gi := by
    rw [← hgi]; exact (compactGenIdx_compact_ge hs.wf c r hcr).1
  have heq : compactGenIdx c ki.gens = gi := by
    apply Nat.le_antisymm hle
    apply Nat.le_of_not_lt
    intro hlt
    generalize hgc : compactGenIdx c ki.gens = gc at hlt
    rcases compactGenIdx_stop c ki.gens hne with hs1 | hs1
    · rw [hgc] at hs1; omega
    · rw [hgc] at hs1
      -- the generation `gc` ends at `t`, before `x`
      have hgcne : (ki.gens.getD gc Gen.empty).revs ≠ [] := hs.wf.nonlast gc (by omega)
      have ht : (ki.gens.getD gc Gen.empty).revs.getLastD Rev.zero ∈ (ki.gens.getD gc Gen.empty).revs := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast hgcne]; exact List.getLast_mem hgcne
      have htx := Rev.lt_main_le (hs.cross hlt hgil ht hxgi)
      -- the next generation's first revision `f`, between `t` and `x`
      have hnne : (ki.gens.getD (gc + 1) Gen.empty).revs ≠ [] := by
        rcases Nat.lt_or_eq_of_le (show gc + 1 ≤ gi by omega) with h1 | h1
        · exact hs.wf.nonlast (gc + 1) (by omega)
        · rw [h1]; exact List.ne_nil_of_mem hxgi
      have hf : (ki.gens.getD (gc + 1) Gen.empty).revs.headD Rev.zero ∈
          (ki.gens.getD (gc + 1) Gen.empty).revs := by
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (List.length_pos_iff.2 hnne)]
        exact List.getElem_mem _
      have htf := Rev.lt_main_le (hs.cross (show gc < gc + 1 by omega) (by omega) ht hf)
      have hfx : sint.Z ((ki.gens.getD (gc + 1) Gen.empty).revs.headD Rev.zero).main ≤ sint.Z x.main := by
        rcases Nat.lt_or_eq_of_le (show gc + 1 ≤ gi by omega) with h1 | h1
        · exact Rev.lt_main_le (hs.cross h1 hgil hf hxgi)
        · rw [h1]; exact head_main_le (hs.gen_sorted hgil) hxgi
      obtain ⟨f, rest, hfr⟩ := List.exists_cons_of_ne_nil hnne
      have hfeq : (ki.gens.getD (gc + 1) Gen.empty).revs.headD Rev.zero = f := by rw [hfr]; rfl
      rw [hfeq] at htf hfx
      have hadv : genAdv c (ki.gens.getD gc Gen.empty) (ki.gens.getD (gc + 1) Gen.empty) = true := by
        unfold genAdv genRecreatedAt tombZ
        rw [hfr]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        omega
      rw [hadv] at hs1; cases hs1
  -- the walk at `c` stops at `x` too
  unfold kiAvail
  simp only [heq, hg]
  rcases genWalk_pAbove_spec g.revs c with ⟨-, hall⟩ | ⟨j', hj', hw, hj'c, hall'⟩
  · have := hall x hxg; omega
  · have hjj : j' = j := by
      apply Nat.le_antisymm
      · apply Nat.le_of_not_lt
        intro hlt
        have := hjall j' hj' hlt
        omega
      · apply Nat.le_of_not_lt
        intro hlt
        have := hall' j hj hlt
        rw [hjx] at this
        omega
    subst hjj
    rw [hw, if_neg (by omega)]
    simp only [Int.toNat_natCast, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', hjx,
      Option.getD_some]

theorem kiKeepAvail_holds : kiKeepAvail.law := by
  intro L k r c x hb hcr hxc h
  exact kiKeep_avail (kiOfKey_KiS L hb k) r c x hcr hxc h

/-- No entry of a well-formed log is at revision `0`. -/
theorem logEnts_main_pos (L : Log) (hwf : LogWf L) (hb : LogB L) (e : KvEnt)
    (he : e ∈ logEnts L 0 L.length) : 0 < sint.Z e.rev.main := by
  obtain ⟨j, i, c, kv, -, -, hj, -, -, hc, -, rfl⟩ := logEnts_entry L 0 L.length e he
  have hl := hb.1
  show 0 < sint.Z (W64 j)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    have h0' : L.getD 0 [] = [] := by
      simp [List.getD_eq_getElem?_getD, hwf.1]
    rw [h0'] at hc
    simp at hc
  · word

/-- **An entry a compaction at `c` may delete is not hashed** at any revision `r ≥ c`. -/
theorem keyDel_not_hashWrites (hK : kiKeepAvail.law) (L : Log) (c r : Int) (hwf : LogWf L)
    (hb : LogB L) (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < L.length) (e : KvEnt)
    (he : e ∈ logEnts L 0 L.length) (hdel : KeyDel L c (revBytes e.rev e.tomb)) :
    ¬ hashWrites c r (hashKeep L c r) (hashFilt L c r) e := by
  obtain ⟨-, r', t, hrb, h0, hle, hnk⟩ := hdel
  obtain ⟨-, hre⟩ := revBytes_inj _ _ _ _ hrb
  subst hre
  have hpos := logEnts_main_pos L hwf hb e he
  have hl := hb.1
  rintro ⟨-, hK', -⟩
  have hf : hashFilt L c r = true := by
    unfold hashFilt; simp only [Bool.or_eq_true, decide_eq_true_eq]; right; omega
  have hk := hK' hle hf
  apply hnk
  unfold hashKeep at hk
  split at hk
  · obtain ⟨k, hkk⟩ := hk
    refine ⟨k, hK L k (W64 r) (W64 c) e.rev hb (by word) (by word) hkk⟩
  · obtain ⟨k, hkk⟩ := hk
    refine ⟨k, ?_⟩
    rcases kiKeep_eq (W64 c) (kiOfKey (evsOf L) k) with h | h
    · rw [h] at hkk; cases hkk
    · rw [← h]; exact hkk

theorem hashCut_holds (hK : kiKeepAvail.law) : hashCut.law := by
  intro L c r ents hwf hb hc hcr hr hcut
  obtain ⟨hsub, hdel, -⟩ := hcut
  have hdist : (logEnts L 0 L.length).Pairwise (fun a b => a.rev ≠ b.rev) :=
    (logEnts_codes_sorted L hb.1 hb.2 0 L.length).imp (fun hlt he => by rw [he] at hlt; omega)
  have hents := sublist_eq_filter_rev hsub hdist
  unfold hashOfLog kvHashOf hashInput
  rw [← hents, List.filter_filter]
  congr 4
  apply List.filter_congr
  intro e he
  by_cases hw : hashWrites c r (hashKeep L c r) (hashFilt L c r) e
  · have hin : e ∈ ents := Classical.byContradiction fun hne =>
      keyDel_not_hashWrites hK L c r hwf hb hc hcr hr e he (hdel e he hne) hw
    have h2 : decide (∃ e', e' ∈ ents ∧ e'.rev = e.rev) = true := decide_eq_true ⟨e, hin, rfl⟩
    rw [h2, Bool.and_true]
  · rw [decide_eq_false hw, Bool.false_and]

/-- **`hashCut.law`, proved.** -/
theorem hashCut_holds' : hashCut.law := hashCut_holds kiKeepAvail_holds

/-- The finished compaction's bucket is a cut of the history. -/
theorem cutEntsAt_cut [GooseExts] (L : Log) (c : Int) (hb : LogB L) (hwf : LogWf' L) :
    entsCutAt L c (cutEntsAt L c) := by
  refine ⟨List.filter_sublist, fun e he hne => ?_, fun e₁ h₁ e₂ h₂ hk hlt hne₂ hin₁ => ?_⟩
  · unfold cutEntsAt at hne
    rw [List.mem_filter] at hne
    exact Classical.byContradiction fun hd => hne ⟨he, by simpa using hd⟩
  · unfold cutEntsAt at hne₂ hin₁
    rw [List.mem_filter] at hne₂ hin₁
    have hd₂ : KeyDel L c (revBytes e₂.rev e₂.tomb) :=
      Classical.byContradiction fun hd => hne₂ ⟨h₂, by simpa using hd⟩
    have hd₁ := snap.KeyDel_down hb hwf h₁ h₂ hk hlt hd₂
    have := hin₁.2
    simp only [decide_eq_true_eq] at this
    exact this hd₁

/-- **`storedFresh.law`, proved** (over the fork's `3677461a6`): `hashCut.law` at the finished cut. -/
theorem storedFresh_holds [GooseExts] : storedFresh.law := by
  intro L prev r hwf hwf' hb hp hpr hr
  exact hashCut_holds' L prev r (cutEntsAt L prev) hwf hb hp (by omega) hr (cutEntsAt_cut L prev hb hwf')

end mvcc
end EtcdGrove
end Perennial

end
