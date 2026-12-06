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

(AR-10 graceful rows, step 3, 2026-12-03) `walFilesTorn` now also says nothing is purged (`d.cut = 0`), as the pre's
`walFilesRT` does: `ValidSnapshotEntries` only reads the files (the durable state `d` unchanged).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayout
public import Proof.go_etcd_io.etcd.server.v3.config.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServer
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries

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

/-- **The torn law** (see the file header), in the update form (B4-R R21, 2026-12-06, ledger 2026-12-06 R20; until
then over the owned files `walFilesRT`, which the plain form `wal.ValidSnapshotEntries.tornLawRT` below keeps, derived
by `tornLawRT_of_tornLaw`, `recoverSnapshot.lean`).

The files are read through the caller's crash-aware update at the incarnation `ic`, the shape
`wal.ValidSnapshotEntries.spec`'s update takes (`walRowAt_auNc` builds it from lent rows): committed with the state
unchanged, its commit certifies what `walFilesRT` held of the state read, `walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧
d.pur = 0` (`o = some d`) and `walNamed a.dir ic`. The code-held part of `walFilesRT` (`walUnlockedTok`, the call
permission's half) stays owned and comes back. `bootMetaAt`, `snapDirInvB`, `walAreaHeld` and `zapLoggerOk` are
today's. The post is today's with the update's result `Q o` in place of `walFilesRT` and `walFilesTorn`, and the
torn arm's `walTornI a.dir ic` (what `walFilesTorn` held beside the files).

**It claims no more than the owned form.** (1) The claim about the returned pair is word for word the owned form's
(`snaps ≠ []`; the newest the base pair, or above `σ.base.index'` with `snapSaved γd s.1` or at most `γA.m0.1`), about a
state of which the update certifies exactly `walFilesRT`'s facts (`walFilesFactsC`, `cut = pur = 0`, named), at the
same incarnation, with the same token pinning it (`walUnlockedTok`: no handle open, no segment changes during the call).
(2) The update gives the law no resource to keep: every access commits the state unchanged (`walDirIsI a.dir ic o`
back), and the only thing the law gets out is the caller's `Q o`, which it must return. The owned files are an instance
(`au_own`, as in `specFilesR_of_spec`), and that instance is the plain form `tornLawRT`: this direction (new ⇒ old) keeps
the plain restart's use. The converse is semantic, not derivable (a lent `walDirIsI` does not become an owned one): while
the law holds `walUnlockedTok`, no handle exists and no `Discard`/`Repair`/`Create`/purge can run, so `a.dir`'s state at
`ic` is the same at every access, the pinning the proved `wal.ValidSnapshotEntries.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/storage/wal/ValidSnapshotEntries.lean`) already relies on. A change that weakens
`walUnlockedTok` must revisit this law. (3) The torn arm's `walTornI
a.dir ic` is the persistent mark `walFilesTorn` holds, at the incarnation the files are read at: a read does not change
the incarnation (`walDirIsI a.dir ic` is committed back). What the form adds is only that the reads may be atomic
accesses to files held elsewhere (lent rows) instead of owned across the call: `ValidSnapshotEntries` is read-only, and
this is the logically atomic reading the proved `wal.ValidSnapshotEntries.spec` already gives its other arms. -/
abbrev wal.ValidSnapshotEntries.tornLaw : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (dd : GoString) (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface)
    (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF) (ic : Nat) (Q : Option WalDur → IProp GF),
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
          AU <{ ∃∃ o : Option WalDur, WalFs.walDirIsI a.dir ic o }> @ WalFs.walAuMask, ∅
          <{ WalFs.walDirIsI a.dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            ⌜∃ d : WalDur, o = some d ∧ walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
            WalFs.walNamed a.dir ic ∗ Q o }>))) ∗
      walAreaHeld a qp ∗ bootMetaAt γA γB P bl be ∗
      snapDirInvB (config.snapDirOf dd) γd img Rm }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
        ∃ o : Option WalDur, Q o ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
         ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
           (⌜walNewestPair snaps = some (basePair σ)⌝ ∨
            ∃ s : w64 × w64, ⌜walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
              WalFs.walTornI a.dir ic ∗ (snapSaved γd s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))))) }}

/-- **The torn law over the owned files** (`walFilesRT`): the statement of `tornLaw` until B4-R R21 (2026-12-06), now
derived from it (`wal.ValidSnapshotEntries.tornLawRT_of_tornLaw`, `recoverSnapshot.lean`); what the plain restart's
`specFilesAt_T` uses. -/
abbrev wal.ValidSnapshotEntries.tornLawRT : Prop :=
  ∀ [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (dd : GoString) (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface)
    (γd : GName) (img : w64 → backend.Data → IProp GF)
    (Rm : w64 → IProp GF),
  a.dir = srvWalDirOf dd → WalFs.InArea a.r a.dir go!"wal" → cleanAbsPath a.r → Fs.PathFits a.dir →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
      walFilesRT a id cid σ Hs ∗ walAreaHeld a qp ∗ bootMetaAt γA γB P bl be ∗
      snapDirInvB (config.snapDirOf dd) γd img Rm }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #(a.dir)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      walAreaHeld a qp ∗
      ((⌜err ≠ GoInterface.nil⌝ ∗ walFilesRT a id cid σ Hs) ∨
       ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗ ⌜snaps ≠ []⌝ ∗
         ((⌜walNewestPair snaps = some (basePair σ)⌝ ∗ walFilesRT a id cid σ Hs) ∨
          ∃ s : w64 × w64, ⌜walNewestPair snaps = some s ∧ uint.Z σ.base.index' < uint.Z s.1⌝ ∗
            walFilesTorn a id cid σ Hs ∗ (snapSaved γd s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) }}

end spec

end EtcdGrove
end Perennial
