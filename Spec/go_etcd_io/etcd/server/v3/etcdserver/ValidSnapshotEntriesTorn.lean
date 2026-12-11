/-
(bootstrap restart S6, 2026-12-03, #34; `notes/bootstrap-restart-s6.md`, "(W): the torn law") **What the restart's
torn arm needs from `wal.ValidSnapshotEntries` on a torn incarnation**: a `?` law, an explicit hypothesis of the
results that rest on it (the server `Link`), stated in the server's terms. The WAL's redesign of
`wal.ValidSnapshotEntries.spec`'s torn disjunct (`notes/vse-torn-post.md`, branch `s6-wal/2026-12-03`) targets it.

**Why a law and not the WAL's spec.** The proved spec's torn disjunct says the list is any list
(`wal.ValidSnapshotEntries.spec`). Over the files' history `d.H` alone nothing stronger holds: past the synced
history there can be the frames of several unsynced operations, so a crash can leave a torn commit-only `Save`
followed by a whole `SaveSnapshot` record, which the reader (no `default` arm) then accepts: its pair is a record
of the pre-crash history, not of `d.H`, and no fact over `Hs` (the crash image's `walDanglingValid`) speaks of it
(`notes/vse-torn-post.md`, "Counterexample"). What makes the restart safe is
etcd's order for the writers of snapshot records. The raft loop's (`etcdserver/raft.go`, `raftNode.start`: "Must save
the snapshot file and WAL snapshot entry before saving any other entries or hardstate", `r.storage.SaveSnap(raftSnap)`,
i.e. `(*storage).SaveSnap`, `server/storage/storage.go`, the WAL's `SaveSnapshot`, synced) is for a received snapshot,
whose `.snap.db` was saved and synced in the member's snapshot directory before raft saw the message (`rafthttp`'s
snapshot handler, `snapshotter.SaveDBFrom`, then `Process`). The apply thread's own
(`etcdserver/server.go`, `(*EtcdServer).snapshot`: "This guarantees that Backend's consistent_index is >= index of last
snapshot") runs `s.KV().Commit()` (the backend committed, synced, at the applied index) before `CreateSnapshot` and
`SaveSnap`, and has no `.snap.db`. So every snapshot record the WAL ever holds names a `.snap.db` saved in the
directory, or an index at or below the backend's stored one; the newest `.snap.db` is not purged (`ReleaseSnapDBs`
removes only the dbs below the released snapshot's index, and only after that snapshot's synced `SaveSnapshot`).
`bootstrap`'s own `catchUpWithBackend` writes a snapshot record at the backend's index. The refutation attempts:
`notes/axiom-review/tornlaw-vse.md`.

**What discharges it**: the WAL's redesign of the torn post over the pre-crash history `H0` (`notes/vse-torn-post.md`
on branch `s6-wal/2026-12-03`), with the server's facts on the snapshot records of `H0` (their `.snap.db` saved, or their
index at most the backend's).

**The law.** On the restart's files (`walFilesRT`, nothing purged, maybe torn) in the member's WAL directory
(`a.dir = srvWalDirOf dd`), with the opened backend's meta reads (`bootMetaAt γA γB P bl be`, persistent: its stored pair is
`γA.m0`, as `bootstrapBackend` opened it before `recoverSnapshot`) and the member's snapshot directory's bare handle (`snapDirInvB (config.snapDirOf dd) γd …`; F1 option 2, 2026-12-04: until then the open `snapDirInvH`, which a crash restart has only after `bootstrapSnapshot`'s prefix):
the area's share back, and an error with the files back, or the pairs returned (frozen `*walpb.Snapshot`s,
`walSnapsAt`, at least one) whose newest is
* `σ`'s base pair (`basePair σ`), with the files back; or
* (only on a torn incarnation: the files come back as `walFilesTorn`) a pair `s` above `σ`'s base index whose
  `.snap.db` is saved in the directory (`snapSaved γd s.1`), or at or below the opened backend's stored index `γA.m0.1` (an
  apply-thread snapshot: `recoverSnapshot` then keeps the backend and opens no `.snap.db`).

The first case is what the proved spec gives on a non-torn incarnation (`wal.ValidSnapshotEntries.specFilesR_of_spec`'s
argument); the law claims only the second for a torn one. Its inputs are the opened backend's meta reads (what an
apply-thread snapshot's index is bounded by) and the directory's handle (the fact that names the revived pair's `.snap.db` is the
directory's, `snapSaved`, as the revival's take needs it, `snapDir_take`): nothing of the crash image's rows covers a
pair of the pre-crash history beyond `Hs` (`walDanglingValid` is over `Hs`). Lean-first; not proved
(`?` in the server `Link`).

(F12 (D1e), 2026-12-10, coordinator-E #84 7592991592, ledger) **Per incarnation**: the files are `walFilesRTI a i …`
(`walFilesRT`'s rows at the incarnation `i`, `walFilesRT_RTI`) in the pre, the error arm and the base arm, so that a
caller holding a persistent fact of `i` (the torn witness `walTornI a.dir i`, case (D) of `memberAreasLeft`) can tie it
to the files it gets back. `ValidSnapshotEntries` only reads the files under the lock token, its update committing the
state unchanged at the incarnation it is given (`wal.ValidSnapshotEntries.spec`).

(AR-10 graceful rows, step 3, 2026-12-03) `walFilesTorn` now also says nothing is purged (`d.cut = 0`), as the pre's
`walFilesRT` does: `ValidSnapshotEntries` only reads the files (the durable state `d` unchanged).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayout
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The torn law** (see the file header). -/
abbrev wal.ValidSnapshotEntries.tornLaw : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (dd : GoString) (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface)
    (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (i : Nat),
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesRTI a i id cid σ Hs ∗ walAreaHeld a qp ∗ bootMetaAt γA γB P bl be ∗
      snapDirInvB (config.snapDirOf dd) γd img Rm }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ walFilesRTI a i id cid σ Hs) ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
         ((⌜walNewestPair snaps = some (basePair σ)⌝ ∗ walFilesRTI a i id cid σ Hs) ∨
          ∃ s : w64 × w64, ⌜walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
            walFilesTorn a id cid σ Hs ∗ (snapSaved γd s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}

end spec

end EtcdGrove
end Perennial
