/- A compaction can skip entries already removed by an earlier job.
Only the order and coverage of entries that the hasher writes matter. -/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__scheduleCompaction

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc

open Classical go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts]

private theorem kvHashBytes_filter (hv : kvHasher) (A : GMap Revision Unit)
    (es : List (GoString × GoString)) :
    kvHashBytes hv A (es.filter fun p => decide (kvHashWk hv A p.1)) = kvHashBytes hv A es := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    unfold kvHashBytes at ih ⊢
    by_cases hw : kvHashWk hv A p.1
    · rw [List.filter_cons_of_pos (by exact decide_eq_true hw), List.flatMap_cons,
        List.flatMap_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using hw), List.flatMap_cons, ih,
        kvHashOut, ite_eq_right hw, List.nil_append]

/-- The walk reads actual history entries in strictly increasing key order.
If the walk contains every pair selected by the model, its checksum equals
the canonical hash, regardless of which other entries it encountered. -/
theorem hashWalk_hash {log : Log} {c r : Int} {seen : List (GoString × GoString)}
    {hv : kvHasher} {A : GMap Revision Unit}
    (hread : ∀ p ∈ seen, p ∈ bucketOf log) (hsort : (seen.map Prod.fst).Pairwise go.GoStringLt)
    (hcover : ∀ e ∈ logEnts log 0 log.length,
      hashWrites c r (hashKeep log c r) (hashFilt log c r) e → e.pair ∈ seen)
    (hb : LogB log) (hp : kvHashParams hv A c r (hashKeep log c r) (hashFilt log c r)) :
    _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes hv A seen) =
      hashOfLog log c r := by
  let es := logEnts log 0 log.length
  let sel := fun p : GoString × GoString => decide (kvHashWk hv A p.1)
  have hsub : ∀ e ∈ es, 0 ≤ sint.Z e.rev.sub :=
    fun e he => (logEnts_bounds log hb.1 hb.2 0 log.length (Nat.le_refl _) e he).2
  have heq : seen.filter sel = (es.map KvEnt.pair).filter sel := by
    have hs : (seen.filter sel).Pairwise (fun a b => go.GoStringLt a.1 b.1) :=
      (List.pairwise_map.mp hsort).sublist List.filter_sublist
    have ht : ((es.map KvEnt.pair).filter sel).Pairwise (fun a b => go.GoStringLt a.1 b.1) := by
      apply List.Pairwise.sublist List.filter_sublist
      rw [List.pairwise_map]
      exact logEnts_keys_sorted log hb.1 hb.2 0 log.length
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (go.goStringLt_asymm h h').elim) hs ht
    have hne : ∀ {a b : GoString × GoString}, go.GoStringLt a.1 b.1 → a ≠ b := by
      rintro a b h rfl
      exact go.goStringLt_irrefl _ h
    have hn : (seen.filter sel).Nodup := hs.imp hne
    have hn' : ((es.map KvEnt.pair).filter sel).Nodup := ht.imp hne
    rw [List.perm_ext_iff_of_nodup hn hn']
    intro p
    simp only [List.mem_filter, List.mem_map, sel, decide_eq_true_eq]
    constructor
    · rintro ⟨hseen, hw⟩
      have hmem := hread p hseen
      rw [bucketOf_logEnts, List.mem_map] at hmem
      exact ⟨hmem, hw⟩
    · rintro ⟨⟨e, he, rfl⟩, hw⟩
      exact ⟨hcover e he ((kvHashWk_pair_iff hp e (hsub e he)).mp hw), hw⟩
  rw [← kvHashBytes_filter hv A seen, heq, kvHashBytes_filter]
  exact kvHashBytes_kvHashOf hp es hsub

/-- A compaction walk additionally bounds each entry's revision. -/
theorem compactionReads_hash {log : Log} {c r : Int} {seen : List (GoString × GoString)}
    {hv : kvHasher} {A : GMap Revision Unit}
    (hread : compactionReads log r seen) (hsort : (seen.map Prod.fst).Pairwise go.GoStringLt)
    (hcover : ∀ e ∈ logEnts log 0 log.length,
      hashWrites c r (hashKeep log c r) (hashFilt log c r) e → e.pair ∈ seen)
    (hb : LogB log) (hp : kvHashParams hv A c r (hashKeep log c r) (hashFilt log c r)) :
    _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ kvHashBytes hv A seen) =
      hashOfLog log c r := by
  apply hashWalk_hash _ hsort hcover hb hp
  intro p hseen
  obtain ⟨e, he, rfl, _⟩ := hread p hseen
  rw [bucketOf_logEnts]
  exact List.mem_map_of_mem he

end Perennial.EtcdGrove.mvcc
