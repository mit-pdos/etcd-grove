/- Interpret the digest and revisions returned by unsafeHashByRev at
the sample used to select the keep set and the bucket cut. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashAnswer
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashInputBridge

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc

open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts]

/-- The walk need only see a permitted cut at the sampled compaction
revision. No global assumption about completion of compaction is needed. -/
theorem hashAnswerAt.fresh {L : Log} {es : List KvEnt} {c r req cur : w64}
    {kh : KeyValueHash} {A : GMap Revision Unit} {b : Bool}
    (hb : LogB L) (hw : LogWf L) (hcut : entsCutAt L (sint.Z c) es)
    (hcur : sint.Z cur = (L.length : Int) - 1) (hpos : 1 ≤ sint.Z cur)
    (hsel : r = if req = W64 0 then cur else req)
    (hc : -1 ≤ sint.Z c) (hcr : sint.Z c ≤ sint.Z r) (hr : sint.Z r ≤ sint.Z cur)
    (hkeep : hashKeepIs A b (hashKeep L (sint.Z c) (sint.Z r)) (hashFilt L (sint.Z c) (sint.Z r)))
    (hkc : kh.CompactRevision' = c) (hkr : kh.Revision' = r)
    (h : kvHasher) (hpc : h.compactRevision' = c) (hpr : h.revision' = r) (hf : h.exactKeep' = b)
    (hd : kh.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32
      ((go!"key" : List w8) ++ kvHashBytes h A (es.map KvEnt.pair))) :
    hashAnswerAt L (sint.Z c) req kh cur := by
  subst b
  have hrl : sint.Z r < L.length := by omega
  have hp := hkeep.params hpc hpr hb hcr hrl
  refine ⟨hb, .inr ⟨?_, ?_⟩⟩
  · unfold hashAtLog
    rw [hkc, hkr, hd, kvHashBytes_hashOfLog hp hw hb hc hcr hrl hcut]
    exact ⟨hc, hcr, hrl, Int.le_refl _, rfl⟩
  · rw [hkc, hkr, hsel]
    split
    · exact ⟨rfl, hpos, hcur, rfl⟩
    · exact ⟨rfl, by omega⟩

end Perennial.EtcdGrove.mvcc

end
