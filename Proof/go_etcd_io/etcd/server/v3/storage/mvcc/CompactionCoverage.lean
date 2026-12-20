/- Coverage across the range reads of scheduleCompaction. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactionBatch
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactionHash
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactionRange
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactionStart

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.mvcc

variable [GooseExts]

/-- Every entry needed by the digest has been visited or remains at or
above the cursor in the keys saved by the lock. -/
def scanPending (log : Log) (c r : Int) (bs : GoString)
    (seen : List (GoString × GoString)) (keys : List GoString) : Prop :=
  -1 ≤ c ∧ ∀ e ∈ logEnts log 0 log.length,
    hashWrites c r (hashKeep log c r) (hashFilt log c r) e →
      e.pair ∈ seen ∨ (go.GoStringLe bs e.pair.1 ∧ e.pair.1 ∈ keys)

/-- Between range read and unlock only this batch's keys can be deleted. -/
def scanDeletes (L : List (GoString × GoString)) (X0 X : backend.VData) : Prop :=
  (∀ k, (X0.lookup (keyName, k)).isSome → (X.lookup (keyName, k)).isSome) ∧
  ∀ k, k ∉ L.map Prod.fst → (X.lookup (keyName, k)).isSome = (X0.lookup (keyName, k)).isSome

variable {log ilog : Log} {c : Int} {rev : w64} {m m' : Bucket} {X0 X : backend.VData}
    {bs : GoString} {seen L R : List (GoString × GoString)} {keys : List GoString}

theorem scanDeletes.step {e : GoString × GoString} (h : scanDeletes L X0 X)
    (he : e ∈ L) {X' : backend.VData}
    (hd : ∀ k, (X'.lookup (keyName, k)).isSome =
      ((X.lookup (keyName, k)).isSome || decide (k = e.1))) : scanDeletes L X0 X' := by
  constructor
  · intro k hk; rw [hd, h.1 k hk]
  intro k hk
  have hne : k ≠ e.1 := fun hke => hk (hke.symm ▸ List.mem_map_of_mem he)
  simp only [hd, h.2 k hk, decide_eq_false hne, Bool.or_false]

/-- Once the batch lock is held, the full range covers every remaining
entry, even though the backing log may have grown. -/
def scanRange (log : Log) (c r : Int) (seen R : List (GoString × GoString))
    (m : Bucket) (X : backend.VData) : Prop :=
  -1 ≤ c ∧ ∀ e ∈ logEnts log 0 log.length,
    hashWrites c r (hashKeep log c r) (hashFilt log c r) e →
      e.pair ∈ seen ∨ (e.pair ∈ R ∧ snap.physLookup m X e.pair.1 ≠ none)

theorem scanRange_open (hb : LogB log) (hi : LogB ilog) (hwf : LogWf log)
    (hpre : log <+: ilog ∨ ilog <+: log) (hcr : c ≤ sint.Z rev)
    (hr : sint.Z rev < log.length) (hri : sint.Z rev < ilog.length)
    (hmax : sint.Z rev < 2 ^ 63 - 1)
    (hsub : ∀ k v, m'.lookup k = some v → (bucketMap ilog).lookup k = some v)
    (hex : ∀ k, snap.physLookup m X0 k ≠ none → (m'.lookup k).isSome)
    (hkeys : ∀ k ∈ keys, snap.physLookup m X0 k ≠ none)
    (h : (bs = List.replicate 17 (W8 0) ∧ -1 ≤ c ∧
        ∃ ents, entsCutAt ilog c ents ∧ ∀ k, snap.physLookup m X0 k = (bucketOfEnts ents).lookup k) ∨
      scanPending log c (sint.Z rev) bs seen keys) :
    scanRange log c (sint.Z rev) seen (bucketRange m' bs (u64Be (rev + W64 1))) m X0 := by
  refine ⟨h.elim (fun h => h.2.1) (fun h => h.1), ?_⟩
  intro e he hw
  by_cases hvis : e.pair ∈ seen
  · exact Or.inl hvis
  have ⟨hlo, hphys⟩ : go.GoStringLe bs e.pair.1 ∧ snap.physLookup m X0 e.pair.1 ≠ none := by
    rcases h with ⟨rfl, hc, ents, hcut, hB⟩ | h
    · exact ⟨snap.zeros_le _ _, compactionStart hpre hb hi hwf hc hcr hr hri hcut hB e he hw⟩
    obtain ⟨hlo, hk⟩ := (h.2 e he hw).resolve_left hvis
    exact ⟨hlo, hkeys _ hk⟩
  exact Or.inr ⟨compactionRangeHit hb hi hpre hr hri he hw.1 hsub (hex _ hphys) hlo
    (batch_key_lt_end hb he hw.1 hmax), hphys⟩

theorem scanRange.short {n : Nat} {r : Int} (h : scanRange log c r seen R m X0)
    (htake : R.take n = L) (hlt : L.length < n) :
    ∀ e ∈ logEnts log 0 log.length, hashWrites c r (hashKeep log c r) (hashFilt log c r) e →
      e.pair ∈ seen ++ L := by
  rw [← htake, List.length_take] at hlt
  rw [← htake, List.take_of_length_le (by omega : R.length ≤ n)]
  intro e he hw
  exact List.mem_append.mpr ((h.2 e he hw).imp_right And.left)

/-- The next cursor is past everything visited. Unvisited entries are
still physical at unlock, as all the deletes are behind the cursor. -/
theorem scanRange.next {n : Nat} {r : Int} {r0 : Rev} {t0 : Bool}
    (hb : LogB log) (hread : compactionReads log r (seen ++ L))
    (hs : (R.map Prod.fst).Pairwise go.GoStringLt) (htake : R.take n = L)
    (hr0 : snap.RevOk r0) (hlast : (L[L.length - 1]?).map Prod.fst = some (revBytes r0 t0))
    (hpos : 0 < L.length) (hd : scanDeletes L X0 X)
    (h : scanRange log c r seen R m X0) (hkeys : ∀ k, snap.physLookup m X k ≠ none → k ∈ keys) :
    scanPending log c r (revBytes (snap.revSucc r0) false) (seen ++ L) keys := by
  refine ⟨h.1, ?_⟩
  have ha : ∃ a ∈ logEnts log 0 log.length, revBytes a.rev a.tomb = revBytes r0 t0 := by
    have hl : L.length - 1 < L.length := by omega
    obtain ⟨a, ha, heq, _⟩ := hread _ (List.mem_append_right _ (List.getElem_mem hl))
    rw [List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at hlast
    exact ⟨a, ha, (congrArg Prod.fst heq).trans hlast⟩
  intro e he hw
  by_cases hv : e.pair ∈ seen ++ L
  · exact Or.inl hv
  rw [List.mem_append, not_or] at hv
  obtain ⟨hr, hp⟩ := (h.2 e he hw).resolve_left hv.1
  have hle := batch_cursor_le_key hs htake hr hv.2 hr0 hlast hpos hb he ha
  have hmiss : e.pair.1 ∉ L.map Prod.fst := by
    intro hm
    obtain ⟨p, hmem, heq⟩ := List.mem_map.mp hm
    have hlt := batch_keys_lt_cursor hs htake hr0 hlast hpos p hmem
    rw [heq] at hlt
    rcases hle with hle | hle
    · rw [hle] at hlt; exact go.goStringLt_irrefl _ hlt
    exact go.goStringLt_asymm hlt hle
  refine Or.inr ⟨hle, hkeys _ ?_⟩
  unfold snap.physLookup
  rw [hd.2 _ hmiss]
  exact hp

end Perennial.EtcdGrove.mvcc
