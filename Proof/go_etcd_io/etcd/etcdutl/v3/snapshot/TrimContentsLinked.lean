/- Connect saveDB's concrete post-trim data to the backup comparison and
the model of the subsequent membership and consistent-index writes. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotRestoreLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.TrimSessionLinked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore

open Iris Iris.BI backend backend.SnapshotPipe
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

/-- The raw records in comparison order are unchanged, including the
distinction between an absent Key bucket and an empty one. -/
theorem trimHistory (D : Data) :
    Restore.history (D.insert mvcc.membersBI.name ∅) = Restore.history D := by
  unfold Restore.history
  rw [GMap.lookup_insert_ne _ _ (show mvcc.membersBI.name ≠ schema.keyName by decide)]

/-- The old consistent index and term are still present at the end of saveDB.
The new index belongs to the later WAL and snapshot step. -/
theorem trimMetaIs (D : Data) (m : MetaCI) :
    metaIs (D.insert mvcc.membersBI.name ∅) m ↔ metaIs D m := by
  simp only [metaIs, dget,
    GMap.lookup_insert_ne _ _ (show mvcc.membersBI.name ≠ schema.metaName by decide)]

variable [GooseExts]

/-- Reuse the original log receipt, the revision and both compaction markers
across the concrete membership deletion. -/
theorem trimImage (D : Data) [GooseInterp] {GF : BundledGFunctors}
    [GooseGlobalGS HasLC.hasLC GF] {L : mvcc.Log} {c : Int} {u : Bool} :
    mvcc.api.mvccImage (GF := GF) D L c u ⊢
      mvcc.api.mvccImage (D.insert mvcc.membersBI.name ∅) L c u := by
  apply mvcc.api.mvccImage_congr
  · intro k
    unfold dget
    rw [GMap.lookup_insert_ne _ _ (show mvcc.membersBI.name ≠ schema.keyName by decide)]
  all_goals
    unfold dget
    rw [GMap.lookup_insert_ne _ _ (show mvcc.membersBI.name ≠ schema.metaName by decide)]

/-- Starting the remaining writes on the saved file has the same result as
the full rewrite model with exactly the key visited by the trim callback. -/
theorem trimRewritten (D : Data) (id : w64) (v : GoString)
    (hmem : bktEnts (bktOf D mvcc.membersBI.name) = [(types.idStr id, v)])
    (peers : List apply.MemberM) :
    Restore.rewritten (D.insert mvcc.membersBI.name ∅) [] [] peers =
      Restore.rewritten D [types.idStr id] [] peers := by
  rw [← schema.Trim.after_eq D id v hmem]
  rfl

end Perennial.EtcdGrove.restore
