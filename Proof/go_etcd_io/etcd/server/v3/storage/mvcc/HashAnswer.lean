/- The hash of an MVCC sample. Revision zero forces a fresh read.
A cached positive revision may have an older compaction floor. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashModel
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.mvcc

open go_etcd_io.etcd.server.v3.storage.mvcc

variable [GooseExts]

/-- Bounds shared by the stored and fresh paths. -/
def hashAtLog (L : Log) (crev : Int) (kh : KeyValueHash) : Prop :=
  -1 ≤ sint.Z kh.CompactRevision' ∧ sint.Z kh.CompactRevision' ≤ sint.Z kh.Revision' ∧
  sint.Z kh.Revision' < L.length ∧ sint.Z kh.CompactRevision' ≤ crev ∧
  kh.Hash' = hashOfLog L (sint.Z kh.CompactRevision') (sint.Z kh.Revision')

/-- The header is read separately for a cached answer. Only a zero request
forces the hash and both current revisions to be from one sample. -/
def hashAnswerAt (L : Log) (crev : Int) (rev : w64) (kh : KeyValueHash) (cur : w64) : Prop :=
  LogB L ∧ (sint.Z rev < 0 ∨ hashAtLog L crev kh ∧
    (if rev = W64 0 then kh.Revision' = cur ∧ 1 ≤ sint.Z cur ∧
        sint.Z cur = (L.length : Int) - 1 ∧ sint.Z kh.CompactRevision' = crev
     else kh.Revision' = rev ∧ sint.Z cur < L.length))

theorem hashAnswerAt.nonneg {L : Log} {c : Int} {rev : w64} {kh : KeyValueHash} {cur : w64}
    (ha : hashAnswerAt L c rev kh cur) (h : 0 ≤ sint.Z rev) :
    hashAtLog L c kh ∧ sint.Z cur < L.length := by
  obtain ⟨hk, hr⟩ := ha.2.resolve_left (Int.not_lt.mpr h)
  refine ⟨hk, ?_⟩
  split at hr <;> omega

theorem hashAnswerAt.zero {L : Log} {c : Int} {kh : KeyValueHash} {cur : w64}
    (ha : hashAnswerAt L c (W64 0) kh cur) :
    hashAtLog L c kh ∧ kh.Revision' = cur ∧ 1 ≤ sint.Z cur ∧
      sint.Z cur = (L.length : Int) - 1 ∧ sint.Z kh.CompactRevision' = c := by
  simpa only [ite_true] using (ha.2.resolve_left (by decide))

theorem hashAnswerAt.stored {L : Log} {c : Int} {r cur : w64} {kh : KeyValueHash}
    (hb : LogB L) (hk : hashAtLog L c kh) (hr : r ≠ W64 0)
    (he : kh.Revision' = r) (hu : sint.Z cur < L.length) :
    hashAnswerAt L c r kh cur :=
  ⟨hb, .inr ⟨hk, by rw [ite_eq_right hr]; exact ⟨he, hu⟩⟩⟩

end Perennial.EtcdGrove.mvcc

end
