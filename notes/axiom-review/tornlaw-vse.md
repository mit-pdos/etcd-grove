# `wal.ValidSnapshotEntries.tornLaw` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/ValidSnapshotEntriesTorn.lean`)

2026-12-03. Bootstrap restart S6 (#34, branch `s6-torn/2026-12-03`, `notes/bootstrap-restart-s6.md`). A `?` law, not
an `axiom`: an explicit hypothesis of the results that rest on it (the server `Link`). It replaces the draft's (W)
(`walValidSnapsAt … c`), which the WAL session refuted (`notes/vse-torn-post.md`, branch `s6-wal/2026-12-03`).
Approved as a law by etcd-grove-03 (#50 7372357657). Reviewed here in the `axiom` skill's manner: try to build a Go run
(etcd's own use of the WAL) after which the law's conclusion is false.

**2026-12-06, B4-R R21: the update form.** The law now reads the files through the caller's crash-aware update
(`walDirIsI a.dir ic o`, committed unchanged, its commit certifying `walFilesFactsC`, `cut = pur = 0`, `walNamed`) in place
of owning `walFilesRT`; the owned statement is `tornLawRT`, derived. It reads the same pinned files: the law keeps
`walUnlockedTok` and the call permission's half owned for the whole call, so no handle, `Discard`, `Repair`, `Create` or
purge changes `a.dir` between its accesses, and a crash is excluded by `notCrashed`. The form widens where the law is
applied (crash mode, the slot's lent rows), not the physical states it must cover: the review below stands as is. Fresh
non-author review: SAFE (2026-12-06, the claim word for word, nothing dropped; its two documentation fixes applied).

## The statement

On the restart's files (`walFilesRT a id cid σ Hs`: nothing purged, maybe torn) in the member's WAL directory, with the
opened backend's meta reads (`bootMetaAt γA …`: its stored pair is `γA.m0`) and the member's snapshot directory's handle
(`snapDirInvH (snapDirOf dd) γd …`), `ValidSnapshotEntries` returns an error with the files back, or pairs (at least one)
whose newest is `basePair σ` with the files back, or, the incarnation torn (`walFilesTorn`), a pair `s` with
`σ.base.index' < s.1` and `snapSaved γd s.1 ∨ s.1 ≤ γA.m0.1`.

The non-torn half is what the proved `wal.ValidSnapshotEntries.spec` gives (`specFilesR_of_spec`'s argument); the claim
is the torn half. What the restart needs it for: `recoverSnapshot` takes `RecoverSnapshotBackend`'s recovery at the
newest pair when its index is above the opened backend's (`γA.m0.1 < s.1`); there the `.snap.db` must be in the
directory (else `OpenSnapshotBackend` errs and `recoverSnapshot` `Panic`s, not a safe run), and `snapSaved` is what
`snapDir_take` takes it out with.

## Go writers of snapshot records (the etcd pin, `server/etcdserver/`)

1. **A received snapshot**: `raft.go`, `raftNode.start`, `r.storage.SaveSnap(raftSnap)` ("Must save the snapshot file and
   WAL snapshot entry before saving any other entries or hardstate") → `(*storage).SaveSnap`
   (`server/storage/storage.go`) → WAL `SaveSnapshot` (writes the record, then syncs). The snapshot reached raft through
   `rafthttp`'s snapshot handler, which saved its `.snap.db` first (`snapshotter.SaveDBFrom`: written, synced, renamed;
   `WalNamesK.sd`'s docstring, T6). So the record's `.snap.db` is saved before the record is written.
2. **The apply thread's own snapshot**: `server.go`, `(*EtcdServer).snapshot`: `s.KV().Commit()` ("This guarantees that
   Backend's consistent_index is >= index of last snapshot"; the bbolt commit syncs), then `CreateSnapshot(ep.appliedi)`,
   then `SaveSnap`. No `.snap.db`; the backend's durable index is at least the record's.
3. **`bootstrap`'s catch-up**: `catchUpWithBackend` writes a snapshot record at the backend's index (row 3's F2).
4. `Create`'s `walpb.Snapshot{}` at `(0, 0)`.

The backend's stored index never decreases across these runs (commits move it up; the only replacement, the
`.snap.db` recovery, happens only when the backend's index is below the snapshot's). `.snap.db` files are removed only by
`ReleaseSnapDBs(snap)` (`(*storage).Release`), below `snap`'s index, after `snap`'s `SaveSnapshot` returned (synced).

## Runs considered

- **A commit-only `Save` left unsynced, then a crash tearing its `Type` byte** (the WAL session's base case). The reader
  skips the type-0 record (no `default` arm). The pairs are `Hs`'s; the filter's commit is the last state record read,
  `Hs`'s (or a later one's of the unsynced region). A pair `s ≠ basePair σ` that passes is a record of `Hs` above its
  last commit (dangling): written by (1) or (2), since (3)/(4) are at or below the commit then. (1): its `.snap.db` was
  saved; could a later `Release` have removed it? `Release(k)` runs after a synced `SaveSnapshot(k)`, `k > s.1`, so `k`
  is in `Hs`, and every state record before it is too (the sync makes them durable); raft's commit is at least `s.1`
  once `s` is installed, so the state record that follows `s` (before `k`) has commit `≥ s.1`, making `s` not dangling.
  So the db is there: `snapSaved`. (2): `s.1 ≤` the backend's index. **Holds.**
- **An unsynced commit-only `Save`, then a `SaveSnapshot` record written but not synced, then a crash** (the WAL session's
  counterexample to the old (W)): the torn `Save` is skipped and the snapshot record `(10, t)` read, though not in `Hs`.
  By (1), its `.snap.db` was saved before the record (and no `Release` of a later snapshot ran: none returned); by (2),
  `KV().Commit()` put the backend at `≥ 10`, so `s.1 ≤ γA.m0.1` and `recoverSnapshot` keeps the backend. **Holds** (this
  is why the conclusion has the backend alternative).
- **`RecordSnapshotDrop`'s record written but not synced** (a previous boot's `openWALFromSnapshot`, right after its
  `ReadAll`). The drop removes the collected pairs above its hard state's commit, which is the last commit of the history
  that boot read, at least `σ`'s base index. So `basePair σ` survives, and the newest is `basePair σ` or a pair kept
  from the cases above. A drop cannot add a pair. **Holds.**
- **`Repair`'s truncation** (a previous boot's): it cuts the torn tail at the last valid record; it writes no snapshot
  record and only shortens the readable records. This boot's `Repair` runs after `ValidSnapshotEntries`. **Holds.**
- **A received snapshot whose `SaveSnapshot` frame is durable but the incarnation torn earlier**: as the second run, by
  (1). **Holds.**
- **A pair `s` at `σ`'s base index with another term, or below it**: two snapshot records at one index have the same
  term (both are of committed entries); the newest of a list holding `basePair σ` has index `≥ σ.base.index'` (the base
  passes the filter, whose commit is at least `Hs`'s last, since commits never decrease and drops do not remove it).
  So `s ≠ basePair σ` gives `σ.base.index' < s.1`. **Holds.**

No refuting Go run was found.

## A caveat of the model, not of Go

W1's trusted claim on a torn frame's byte 9 (`Typ89At`) allows any writer type (1..6 but 4), not only the frame's own or
0. In the model, a torn state frame could then read back as a snapshot record (type 5) and decode its data as a
`walpb.Snapshot`, a pair no writer made. On a disk each byte is old (0 here: preallocated or `ZeroToEnd`) or new (the
frame's own type), so Go cannot see it. Discharging the law from the WAL's spec therefore needs W1's byte-9 claim
sharpened to old-or-new (as the draft's (W) noted), besides the torn post over the pre-crash history `H0`.

## Trust impact

A hypothesis (`?`) of the server `Link`'s results that use the torn arm (`wp_bootstrapCrashContract`, once relinked), in
place of `h_tornObl`. Not in `etc/tcb-baseline.txt` (not an axiom).
