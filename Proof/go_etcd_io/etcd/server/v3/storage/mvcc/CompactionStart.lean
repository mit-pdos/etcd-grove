/- Coverage of a compaction hash at the first batch, when the log that
selected the keep map and the log describing the bucket may differ. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreCut
import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Compact

@[expose] public section

namespace Perennial.EtcdGrove.mvcc

variable [GooseExts]

/-- The first batch still has every entry the hash will use. Both logs contain
the target revision, so their differing suffixes affect neither membership up
to that revision nor deletability at the previous compact revision. -/
theorem compactionStart {log ilog : Log} {c r : Int} {ents : List KvEnt}
    {m : Bucket} {X : backend.VData} (hpre : log <+: ilog ∨ ilog <+: log)
    (hb : LogB log) (hbi : LogB ilog) (hwf : LogWf log)
    (hc : -1 ≤ c) (hcr : c ≤ r) (hr : r < log.length) (hri : r < ilog.length)
    (hcut : entsCutAt ilog c ents)
    (hB : ∀ k, snap.physLookup m X k = (bucketOfEnts ents).lookup k) :
    ∀ e ∈ logEnts log 0 log.length, hashWrites c r (hashKeep log c r) (hashFilt log c r) e →
      snap.physLookup m X e.pair.1 ≠ none := by
  intro e he hw
  have hei : e ∈ logEnts ilog 0 ilog.length := by
    rcases hpre with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
    · obtain ⟨_, h, -⟩ := logEnts_append_later log tail hbi
      rw [h]
      exact List.mem_append_left _ he
    · obtain ⟨_, h, hlater⟩ := logEnts_append_later ilog tail hb
      rw [h, List.mem_append] at he
      exact he.resolve_right fun hx => Int.not_lt.mpr (hlater e hx) (Int.lt_of_le_of_lt hw.1 hri)
  have hmem : e ∈ ents := by
    apply Classical.byContradiction
    intro hn
    have hd := hcut.2.1 e hei hn
    refine keyDel_not_hashWrites kiKeepAvail_holds log c r hwf hb hc hcr hr e he ?_ hw
    rcases hpre with hp | hp
    · exact (KeyDel_prefix log ilog hp hbi c hc (by omega) _).mp hd
    · exact (KeyDel_prefix ilog log hp hb c hc (by omega) _).mpr hd
  rw [hB, (bucketOfEnts_lookup_iff ilog hbi hcut.1 e.pair.1 e.pair.2).mpr
    (List.mem_map.2 ⟨e, hmem, rfl⟩)]
  simp

end Perennial.EtcdGrove.mvcc
