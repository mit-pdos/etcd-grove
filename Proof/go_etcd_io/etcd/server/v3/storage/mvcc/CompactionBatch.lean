/- Byte boundaries for the physical compaction walk. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.CmpJob
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc

variable [GooseExts]

variable {log : Log} {e : KvEnt} {rev : w64}

/-- The exclusive range end is just the main revision in big endian.
A smaller main revision precedes it for every sub-revision and tombstone. -/
theorem batch_key_lt_end (hb : LogB log) (he : e ∈ logEnts log 0 log.length)
    (hle : sint.Z e.rev.main ≤ sint.Z rev) (hmax : sint.Z rev < 2 ^ 63 - 1) :
    go.GoStringLt e.pair.1 (u64Be (rev + W64 1)) := by
  have h0 := (snap.ent_revOk hb he).1
  have hu : uint.Z e.rev.main < uint.Z (rev + W64 1) := by word
  change go.GoStringLt (revBytes e.rev e.tomb) _
  rw [revBytes_split]
  simpa only [List.append_nil] using RevOrder.u64Be_lt _ _ hu
    ([W8 95] ++ u64Be e.rev.sub ++ (if e.tomb then [W8 116] else [])) []

variable {R L : List (GoString × GoString)} {n : Nat} {r0 : Rev} {t0 : Bool}

omit [GooseExts] in
private theorem cursor_nonneg (hr0 : snap.RevOk r0) :
    0 ≤ sint.Z (snap.revSucc r0).main ∧ 0 ≤ sint.Z (snap.revSucc r0).sub := by
  obtain ⟨hm, hs, hmax⟩ := hr0
  exact ⟨hm, show 0 ≤ sint.Z (r0.sub + W64 1) by word⟩

/-- Any omitted entry lies in the sorted suffix. A plain key and a
tombstone with the same revision would be ordered but would straddle
the cursor. Log uniqueness excludes that case. -/
theorem batch_cursor_le_key (hs : (R.map Prod.fst).Pairwise go.GoStringLt)
    (htake : R.take n = L) (hmem : e.pair ∈ R) (hmiss : e.pair ∉ L)
    (hr0 : snap.RevOk r0) (hlast : (L[L.length - 1]?).map Prod.fst = some (revBytes r0 t0))
    (hpos : 0 < L.length) (hb : LogB log) (he : e ∈ logEnts log 0 log.length)
    (ha : ∃ a ∈ logEnts log 0 log.length, revBytes a.rev a.tomb = revBytes r0 t0) :
    go.GoStringLe (revBytes (snap.revSucc r0) false) e.pair.1 := by
  have hsplit : L ++ R.drop n = R := by rw [← htake, List.take_append_drop]
  rw [← hsplit] at hs hmem
  have htail := (List.mem_append.mp hmem).resolve_left hmiss
  have hcross := (List.pairwise_append.mp (List.pairwise_map.mp hs)).2.2
  have hi : L.length - 1 < L.length := by omega
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hlast
  have hlt := hcross _ (List.getElem_mem hi) _ htail
  rw [hlast] at hlt
  have hrok := snap.ent_revOk hb he
  apply snap.rb_le (cursor_nonneg hr0) ⟨hrok.1, hrok.2.1⟩
  intro hbefore
  rcases (snap.revSucc_lt hr0).mp hbefore with h | h
  · exact go.goStringLt_asymm hlt
      (snap.rb_lt ⟨hrok.1, hrok.2.1⟩ ⟨hr0.1, hr0.2.1⟩ h e.tomb t0)
  · obtain ⟨a, ha, hk⟩ := ha
    have heq := logEnts_rev_inj hb ha he ((revBytes_inj _ _ _ _ hk).2.trans h.symm)
    subst a
    rw [← hk] at hlt
    exact go.goStringLt_irrefl _ hlt

/-- All keys in this batch, including the last tombstone, lie strictly
below the cursor used to start the next scan. -/
theorem batch_keys_lt_cursor (hs : (R.map Prod.fst).Pairwise go.GoStringLt)
    (htake : R.take n = L) (hr0 : snap.RevOk r0)
    (hlast : (L[L.length - 1]?).map Prod.fst = some (revBytes r0 t0))
    (hpos : 0 < L.length) : ∀ p ∈ L, go.GoStringLt p.1 (revBytes (snap.revSucc r0) false) := by
  have hsplit : L ++ R.drop n = R := by rw [← htake, List.take_append_drop]
  rw [← hsplit] at hs
  have hsL := (List.pairwise_append.mp (List.pairwise_map.mp hs)).1
  have hi : L.length - 1 < L.length := by omega
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at hlast
  have hlt : go.GoStringLt (L[L.length - 1]).1 (revBytes (snap.revSucc r0) false) := by
    rw [hlast]
    exact snap.rb_lt ⟨hr0.1, hr0.2.1⟩ (cursor_nonneg hr0)
      ((snap.revSucc_lt hr0).mpr (Or.inr rfl)) t0 false
  intro p hp
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem hp
  by_cases heq : i = L.length - 1
  · subst i; exact hlt
  exact go.goStringLt_trans (List.pairwise_iff_getElem.mp hsL i _ h hi (by omega)) hlt

end Perennial.EtcdGrove.mvcc
