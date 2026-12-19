/- Bytes digested by the two MVCC walks. Only the actual write decisions depend
on the concrete hasher. An entry contributes its key and value in bucket order.
The digest already contains the bucket name when a walk starts. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.SyncModel

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc

open Classical go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts]

/-- The keep map chosen before a walk, together with the hasher's exactKeep flag.
With the filter disabled, the map need not represent the fallback set. -/
structure hashKeepIs (A : GMap Revision Unit) (exactKeep : Bool) (K : Rev → Prop) (f : Bool) : Prop where
  filter : (exactKeep = true ∨ A.size ≠ 0) ↔ f = true
  keep : f = true → ∀ x, (A !! revVal x).isSome = true ↔ K x

/-- The two Go comparisons against `Revision{Main: n + 1}` use signed words.
Both successors must fit. -/
structure kvHashParams (h : kvHasher) (A : GMap Revision Unit)
    (c r : Int) (K : Rev → Prop) (f : Bool) : Prop where
  compact : sint.Z h.compactRevision' = c
  revision : sint.Z h.revision' = r
  compact_lt : c < 2 ^ 63 - 1
  revision_lt : r < 2 ^ 63 - 1
  keep : hashKeepIs A h.exactKeep' K f

variable {h : kvHasher} {A : GMap Revision Unit} {L : Log}
  {c r : Int} {K : Rev → Prop} {f : Bool}

/-- Every entry in a Revision map has the form `revVal x`. -/
theorem keepOfIs_nonempty {w : w64} (ha : keepOfIs A L w) :
    A.size ≠ 0 ↔ ∃ x, keepRevAt L (sint.Z w) x := by
  unfold keepRevAt
  rw [show W64 (sint.Z w) = w by word]
  constructor
  · intro hne
    obtain ⟨x, u, hx⟩ := (GMap.map_size_ne_0_lookup A).mp hne
    refine ⟨revOf x, (ha (revOf x)).mp ?_⟩
    change (A !! x).isSome = true
    rw [hx]; rfl
  · rintro ⟨x, hx⟩ h0
    have hx' := (ha x).mpr hx
    rw [GMap.map_size_empty_inv A h0, GMap.lookup_empty] at hx'
    contradiction

/-- The first map is retained unless it is empty and the compact revision is positive. -/
theorem hashKeepIs.primary {w : w64} (ha : keepOfIs A L w) (hc : A.size = 0 → c ≤ 0) :
    hashKeepIs A false (hashKeep L c (sint.Z w)) (hashFilt L c (sint.Z w)) := by
  have hn := keepOfIs_nonempty ha
  constructor
  · simp only [hashFilt, Bool.or_eq_true, decide_eq_true_eq, ← hn]
    by_cases he : A.size = 0
    · simp [he, Int.not_lt.mpr (hc he)]
    · simp [he]
  · intro hf x
    simp only [hashFilt, Bool.or_eq_true, decide_eq_true_eq, ← hn] at hf
    have hne : A.size ≠ 0 := by
      intro he
      exact (Int.not_lt.mpr (hc he)) (hf.resolve_left (not_not.mpr he))
    rw [hashKeep, ite_eq_left (hn.mp hne), keepRevAt, show W64 (sint.Z w) = w by word]
    exact ha x

/-- With an empty first map and positive compact revision, the second map
filters even if it too is empty. -/
theorem hashKeepIs.fallback {A₀ : GMap Revision Unit} {w v : w64}
    (h₀ : keepOfIs A₀ L w) (he : A₀.size = 0) (hc : 0 < sint.Z v) (ha : keepOfIs A L v) :
    hashKeepIs A true (hashKeep L (sint.Z v) (sint.Z w)) (hashFilt L (sint.Z v) (sint.Z w)) := by
  constructor
  · simp [hashFilt, hc]
  · intro _ x
    have hn := mt (keepOfIs_nonempty h₀).mpr (not_not.mpr he)
    rw [hashKeep, ite_eq_right hn, keepRevAt, show W64 (sint.Z v) = v by word]
    exact ha x

private theorem kvHash_gt_iff (w : w64) (x : Rev) (hsub : 0 ≤ sint.Z x.sub)
    (hw : sint.Z w < 2 ^ 63 - 1) :
    (revOf ({ Main' := w + W64 1, Sub' := 0 } : Revision)).gt (revOf (revVal x)) = true ↔
    sint.Z x.main ≤ sint.Z w := by
  rw [Rev.gt_iff]
  change sint.Z x.main < sint.Z (w + W64 1) ∨
    (x.main = w + W64 1 ∧ sint.Z x.sub < sint.Z (0 : w64)) ↔ _
  word

theorem kvHashW_iff (p : kvHashParams h A c r K f) (e : KvEnt) (hsub : 0 ≤ sint.Z e.rev.sub) :
    kvHashW h A e.rev (if e.tomb then [markTomb] else []) ↔ hashWrites c r K f e := by
  have h₁ := kvHash_gt_iff h.revision' e.rev hsub (p.revision ▸ p.revision_lt)
  have h₂ := kvHash_gt_iff h.compactRevision' e.rev hsub (p.compact ▸ p.compact_lt)
  have ht : (if e.tomb then [markTomb] else []) = [markTomb] ↔ e.tomb = true := by
    cases e.tomb <;> simp
  have hm : (revVal e.rev).Main' = h.compactRevision' ↔ sint.Z e.rev.main = c := by
    change e.rev.main = h.compactRevision' ↔ _
    rw [← p.compact]
    word
  rw [kvHashW, h₁, h₂, p.revision, p.compact, p.keep.filter, hm, ht, hashWrites]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun _ =>
    forall_congr' fun hf => p.keep.keep hf e.rev) Iff.rfl)

theorem kvHashWk_pair_iff (p : kvHashParams h A c r K f) (e : KvEnt) (hsub : 0 ≤ sint.Z e.rev.sub) :
    kvHashWk h A e.pair.1 ↔ hashWrites c r K f e := by
  have hk : e.pair.1 = revBytes e.rev false ++ (if e.tomb then [markTomb] else []) := by
    simp [KvEnt.pair, revBytes, markTomb]
  rw [hk, kvHashWk_iff, kvHashW_iff p e hsub]

theorem kvHashOut_pair (p : kvHashParams h A c r K f) (e : KvEnt) (hsub : 0 ≤ sint.Z e.rev.sub) :
    kvHashOut h A e.pair.1 e.pair.2 = if hashWrites c r K f e then e.pair.1 ++ e.pair.2 else [] := by
  simp only [kvHashOut, kvHashWk_pair_iff p e hsub]

/-- Bytes written after `newKVHasher`, on a prefix or batch of key/value pairs. -/
def kvHashBytes (h : kvHasher) (A : GMap Revision Unit) (es : List (GoString × GoString)) : List w8 :=
  es.flatMap (fun a => kvHashOut h A a.1 a.2)

@[simp] theorem kvHashBytes_nil : kvHashBytes h A [] = [] := rfl

theorem kvHashBytes_append (xs ys : List (GoString × GoString)) :
    kvHashBytes h A (xs ++ ys) = kvHashBytes h A xs ++ kvHashBytes h A ys :=
  List.flatMap_append

theorem kvHashBytes_snoc (xs : List (GoString × GoString)) (k v : GoString) :
    kvHashBytes h A (xs ++ [(k, v)]) = kvHashBytes h A xs ++ kvHashOut h A k v := by
  rw [kvHashBytes_append]
  simp [kvHashBytes]

theorem kvHashBytes_take_succ {es : List (GoString × GoString)} {i : Nat} {k v : GoString}
    (he : es[i]? = some (k, v)) :
    kvHashBytes h A (es.take (i + 1)) = kvHashBytes h A (es.take i) ++ kvHashOut h A k v := by
  rw [take_succ_getElem _ _ _ he, kvHashBytes_snoc]

theorem kvHashBytes_foldl (bs : List w8) (es : List (GoString × GoString)) :
    es.foldl (fun acc a => acc ++ kvHashOut h A a.1 a.2) bs = bs ++ kvHashBytes h A es := by
  induction es generalizing bs with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, kvHashBytes, List.flatMap_cons, List.append_assoc]

theorem kvHashBytes_pairs (p : kvHashParams h A c r K f) (es : List KvEnt)
    (hs : ∀ e ∈ es, 0 ≤ sint.Z e.rev.sub) :
    kvHashBytes h A (es.map KvEnt.pair) =
      ((es.filter (fun e => decide (hashWrites c r K f e))).map
        (fun e => e.pair.1 ++ e.pair.2)).flatten := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hw := kvHashOut_pair p e (hs e List.mem_cons_self)
    specialize ih (fun x hx => hs x (List.mem_cons_of_mem e hx))
    unfold kvHashBytes at ih ⊢
    rw [List.map_cons, List.flatMap_cons, ih, hw]
    by_cases hwrite : hashWrites c r K f e <;> simp [hwrite]

theorem kvHashBytes_hashInput (p : kvHashParams h A c r K f) (es : List KvEnt)
    (hs : ∀ e ∈ es, 0 ≤ sint.Z e.rev.sub) :
    (go!"key" : List w8) ++ kvHashBytes h A (es.map KvEnt.pair) = hashInput c r K f es := by
  rw [kvHashBytes_pairs p es hs]
  rfl

theorem kvHashBytes_kvHashOf (p : kvHashParams h A c r K f) (es : List KvEnt)
    (hs : ∀ e ∈ es, 0 ≤ sint.Z e.rev.sub) :
    _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A (es.map KvEnt.pair)) =
      kvHashOf c r K f es := by
  rw [kvHashBytes_hashInput p es hs]
  rfl

/-- A compaction need not visit the suffix of newer revisions. -/
theorem kvHashBytes_above (p : kvHashParams h A c r K f) (es : List KvEnt)
    (hs : ∀ e ∈ es, 0 ≤ sint.Z e.rev.sub) (hhi : ∀ e ∈ es, r < sint.Z e.rev.main) :
    kvHashBytes h A (es.map KvEnt.pair) = [] := by
  rw [kvHashBytes_pairs p es hs, filter_hashWrites_above _ _ _ _ _ hhi]
  rfl

/-- The job's keep map, revisions and a log bound justify both successor tests. -/
theorem hashKeepIs.params {v w : w64} (hs : hashKeepIs A h.exactKeep' K f)
    (hc : h.compactRevision' = v) (hr : h.revision' = w) (hb : LogB L)
    (hcr : sint.Z v ≤ sint.Z w) (hrl : sint.Z w < L.length) :
    kvHashParams h A (sint.Z v) (sint.Z w) K f := by
  have := hb.1
  exact ⟨by rw [hc], by rw [hr], by omega, by omega, hs⟩

/-- A complete walk of any allowed cut hashes as the canonical log. -/
theorem kvHashBytes_hashOfLog {es : List KvEnt}
    (p : kvHashParams h A c r (hashKeep L c r) (hashFilt L c r))
    (hw : LogWf L) (hb : LogB L) (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < L.length)
    (hcut : entsCutAt L c es) :
    _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A (es.map KvEnt.pair)) =
      hashOfLog L c r := by
  rw [kvHashBytes_kvHashOf p es (fun e he =>
    (logEnts_bounds L hb.1 hb.2 0 L.length (Nat.le_refl _) e (hcut.1.subset he)).2)]
  exact hashCut_holds' L c r es hw hb hc hcr hr hcut

/-- The same conclusion for a prefix ending before all revisions above the bound. -/
theorem kvHashBytes_prefix_hashOfLog {es later : List KvEnt}
    (p : kvHashParams h A c r (hashKeep L c r) (hashFilt L c r))
    (hw : LogWf L) (hb : LogB L) (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < L.length)
    (hcut : entsCutAt L c (es ++ later)) (hhi : ∀ e ∈ later, r < sint.Z e.rev.main) :
    _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A (es.map KvEnt.pair)) =
      hashOfLog L c r := by
  have hfull := kvHashBytes_hashOfLog p hw hb hc hcr hr hcut
  rw [List.map_append, kvHashBytes_append, kvHashBytes_above p later (fun e he =>
    (logEnts_bounds L hb.1 hb.2 0 L.length (Nat.le_refl _) e
      (hcut.1.subset (List.mem_append_right _ he))).2) hhi, List.append_nil] at hfull
  exact hfull

/-- Extending the history after the job chose the keep set has no effect on it. -/
theorem hashKeepIs.append {L' : Log} {b : Bool}
    (hs : hashKeepIs A b (hashKeep L c r) (hashFilt L c r))
    (hb : LogB (L ++ L')) (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < L.length) :
    hashKeepIs A b (hashKeep (L ++ L') c r) (hashFilt (L ++ L') c r) := by
  unfold hashKeep hashFilt
  rw [keepOf_append L L' r hb (by omega) hr, keepOf_append L L' c hb hc (by omega)]
  exact hs

omit [GooseExts] in
/-- When interpreting an untyped key walk as a walk over entries, `bucketKeyOk`
already implies that each signed sub-revision is nonnegative. -/
theorem kvHash_sub_nonneg (e : KvEnt) (hk : bucketKeyOk e.pair.1) : 0 ≤ sint.Z e.rev.sub := by
  obtain ⟨x, rest, hx, _, _, hs⟩ := hk
  have he : e.pair.1 = revBytes e.rev false ++ (if e.tomb then [markTomb] else []) := by
    simp [KvEnt.pair, revBytes, markTomb]
  have hlen : (revBytes e.rev false).length = (revBytes x false).length := by
    rw [revBytes_false_length, revBytes_false_length]
  have heq := (List.append_inj (he.symm.trans hx) hlen).1
  rw [(revBytes_inj _ _ _ _ heq).2]
  exact hs

/-- Direct form for unsafeHashByRev. The caller can identify the map with
the log's keep set later, outside the raw byte walk. -/
theorem kvHashBytes_kvHashOf_map {es : List (GoString × GoString)} {ents : List KvEnt}
    (h : kvHasher) (A : GMap Revision Unit)
    (hc : sint.Z h.compactRevision' < 2 ^ 63 - 1) (hr : sint.Z h.revision' < 2 ^ 63 - 1)
    (hp : es = ents.map KvEnt.pair) (hk : ∀ e ∈ es, bucketKeyOk e.1) :
    _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes h A es) =
      kvHashOf (sint.Z h.compactRevision') (sint.Z h.revision')
        (fun x => (A !! revVal x).isSome = true) (h.exactKeep' || decide (A.size ≠ 0)) ents := by
  subst es
  apply kvHashBytes_kvHashOf (h := h) (A := A)
  · exact ⟨rfl, rfl, hc, hr, by simp [Bool.or_eq_true], fun _ _ => Iff.rfl⟩
  exact fun e he => kvHash_sub_nonneg e (hk _ (List.mem_map_of_mem he))

/-- A raw walk may return its checksum without carrying the hasher.
Only entries for which the flag is enabled need a matching keep set. -/
theorem hashKeepIs.kvHashOf_map {b : Bool} (hs : hashKeepIs A b K f) (c r : Int) (es : List KvEnt) :
    kvHashOf c r (fun x => (A !! revVal x).isSome = true) (b || decide (A.size ≠ 0)) es =
      kvHashOf c r K f es := by
  have hf : (b || decide (A.size ≠ 0)) = f := by
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using hs.filter
  rw [hf]
  have heq : hashWrites c r (fun x => (A !! revVal x).isSome = true) f = hashWrites c r K f := by
    funext e
    apply propext
    unfold hashWrites
    exact and_congr Iff.rfl (and_congr (forall_congr' fun _ =>
      forall_congr' fun h => hs.keep h e.rev) Iff.rfl)
  unfold kvHashOf hashInput
  rw [heq]

end Perennial.EtcdGrove.mvcc
