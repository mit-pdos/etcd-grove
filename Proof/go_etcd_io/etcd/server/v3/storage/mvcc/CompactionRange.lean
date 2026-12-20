/- A batch's exact range contains the canonical pairs at all covered keys.
Successive batches concatenate in strict key order. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BucketRange
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreCut

@[expose] public section

namespace Perennial.EtcdGrove.mvcc

/-- The range read has the key. Its value agrees with the entry chosen from
the job's log because both logs contain the whole target revision. -/
theorem compactionRangeHit [GooseExts] {log ilog : Log} {r : Int}
    {e : KvEnt} {m' : Bucket} {bs endK : GoString}
    (hb : LogB log) (hi : LogB ilog) (hp : log <+: ilog ∨ ilog <+: log)
    (hr : r < log.length) (hri : r < ilog.length)
    (he : e ∈ logEnts log 0 log.length) (her : sint.Z e.rev.main ≤ r)
    (hsub : ∀ k v, m'.lookup k = some v → (bucketMap ilog).lookup k = some v)
    (hhit : (m'.lookup e.pair.1).isSome)
    (hlo : go.GoStringLe bs e.pair.1) (hhi : go.GoStringLt e.pair.1 endK) :
    e.pair ∈ bucketRange m' bs endK := by
  have hei : e ∈ logEnts ilog 0 ilog.length := by
    rcases hp with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
    · obtain ⟨_, h, -⟩ := logEnts_append_later log tail hi
      rw [h]
      exact List.mem_append_left _ he
    · obtain ⟨_, h, hlater⟩ := logEnts_append_later ilog tail hb
      rw [h, List.mem_append] at he
      exact he.resolve_right fun hx => Int.not_lt.mpr (hlater e hx) (Int.lt_of_le_of_lt her hri)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hhit
  have hval := hsub _ _ hv
  rw [← bucketOfEnts_logEnts, (bucketOfEnts_lookup_iff ilog hi (List.Sublist.refl _)
    e.pair.1 e.pair.2).mpr (List.mem_map.2 ⟨e, hei, rfl⟩)] at hval
  have hmem := ((bucketRange_eq_iff m' bs endK _).mp rfl).2 e.pair.1 e.pair.2
  exact hmem.mpr ⟨hv.trans hval.symm, hlo, hhi⟩

/-- The next cursor separates the keys already visited from the next batch. -/
theorem compactionPairwiseAppend {seen L : List (GoString × GoString)} {bs : GoString}
    (hs : (seen.map Prod.fst).Pairwise go.GoStringLt)
    (hbefore : ∀ p ∈ seen, go.GoStringLt p.1 bs)
    (hl : (L.map Prod.fst).Pairwise go.GoStringLt)
    (hafter : ∀ p ∈ L, go.GoStringLe bs p.1) :
    ((seen ++ L).map Prod.fst).Pairwise go.GoStringLt := by
  rw [List.map_append, List.pairwise_append]
  refine ⟨hs, hl, ?_⟩
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
  rcases hafter q hq with heq | hlt
  · rw [← heq]
    exact hbefore p hp
  · exact go.goStringLt_trans (hbefore p hp) hlt

end Perennial.EtcdGrove.mvcc
