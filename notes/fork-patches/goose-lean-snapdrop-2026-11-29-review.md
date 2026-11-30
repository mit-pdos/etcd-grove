# Review: SnapDropType (fix ii-a), fork `goose-lean-snapdrop/2026-11-29` @ bf537f1

Independent reviewer; claims checked against code and own tests. Scratch: `rev-snapdrop/etcd` (patched, plus my `rev_test.go` and `rev2_test.go`)
and `rev-snapdrop/etcd-base` (the patch reversed, plus `revdg_test.go`). No repository was modified.

**Verdict: SOUND WITH FIXES.** The fix is correct for the bug as etcd reaches it, and I found no
reachable unsoundness. There are two fixes: (F1) a latent API hazard I demonstrated, and (F2)
downgrade behaviour that should be documented. There are also two minor items (F3, F4).

## 1. Crash points around the marker: OK
- **Kill between `ReadAll`'s zeroing/fdatasync and the marker.** `TestRevKillBeforeMarker` runs two
  write-mode `Open`+`ReadAll`s with no `RecordSnapshotDrop`, then the restart. Exactly one marker
  is written. A later `Save(commit 13)` leaves the valid set at `[0]`, and the read is base 0 with
  commit 13 and entries up to 13. PASS.
- **Torn marker.** CRC plus `isTornEntry` give `ErrUnexpectedEOF`, then bootstrap's `Repair` loop,
  then a re-read writes the marker again (the author's `TestSnapDropTornIsRepairedAndWrittenAgain`
  passes). A marker torn with stale, non-zero bytes fails the CRC and is fatal. That is the same
  pre-existing class as any synced record and is not new.
- **Durable marker.** `snapSinceDrop` resets at the marker, so no second marker is written. PASS.

## 2. Repeated drops and re-receipt: OK
- `TestRevDropThenReceivedSame`: the record is dropped, then received again and crashed again
  (a second marker), then received a third time with a durable `Save(commit 10)`.
  - Records: `[snap0, hs5, snap10, drop5, snap10, drop5, snap10, hs10]`. Valid: `[0 10]`.
  - The restart at 10 undoes twice, matches the last copy, and clears the stale 11 and 12. PASS.
- Own snapshot at the dropped index: `TestSnapDropThenOwnSnapshotAtSameIndex` passes, and so does
  my multi-segment variant (below).
- Consistency between `validSnapshotEntries` (threshold filter) and `readAll` (undo only while
  undecided) depends on the WAL's commit being monotone.
  - A copy "decided" by a later state with commit >= its index can never sit under a marker whose
    commit is below that index.
  - The commit is monotone: raft never lowers it, and `catchUpWithBackend` and `ForceNewCluster`
    only raise it. Bootstrap therefore never chooses a start that `readAll` then fails to match.

## 3. Purge, ReleaseLockTo, cut and segments: OK
- The marker always follows the records it drops.
  - `fileutil.PurgeFile` removes only a prefix: it is oldest-first and stops at the first locked
    file.
  - So no purge can remove a marker while keeping a record it drops.
  - A marker whose records were purged still means the same thing: every record before it that is
    above its commit was invalid at the restart that wrote it.
- `TestRevSegmentsPurge` (2 KiB segments) checks this end to end.
  - Setup: the dangling `10@1` is in seg0, and `SaveSnapshot` itself cut, so the marker landed in
    seg1 (named 0xd = 13 > 10). Then 27 cut-causing Saves and an own `10@1` follow.
  - The restart at 10 opens seg0, undoes the first copy, and matches the own copy: commit 40,
    entries 11..40.
  - Then `ReleaseLockTo(35)` and a purge of the prefix leave two segments with valid `[35]`, and
    the restart reads entries 36..40. PASS.
- The argument that a dangling record is never before the opened segment at the first restart
  holds for the fork's `cut`: the name is `max(enti, snapi) + 1`, with `snapi` updated by
  `SaveSnapshot`.

## 4. Stale tail, concurrent SaveSnapshot, Repair, type byte: OK
- **Stale tail after a marker** (`TestRevStaleTailAfterMarker`): marker{5}, then stale 13..25@2,
  then a received `20@3`, then `hs{commit 20}`. The restart at 20 reads empty entries, so the
  clearing still fires. The author's `TestReadAllDrops*` tests pass.
- **Concurrent writers.**
  - The marker is written in `openWALFromSnapshot`, which runs from `bootstrapWALFromSnapshot` and
    `catchUpWithBackend` before the raft and apply goroutines exist.
  - The apply loop's own snapshot can never be a non-dangling record above the durable commit:
    `applyAll` waits for `<-apply.notifyc` before `triggerSnapshot`, and `raft.go` sends `notifyc`
    only after `storage.Save`.
  - A commit-only `Save` is unsynced, but the snapshot's later `SaveSnapshot` fsyncs the same file,
    and a cut syncs.
  - So the threshold drops only dangling records, including the interleaving "received R
    dangling, then own lower snapshot".
- **Type byte.**
  - `0xff 0x77` decodes as wire type 7, which is invalid. So no state, entry, snapshot or metadata
    record's data starts with the magic, and a type byte garbled into 6 fails as it did before.
  - A real marker garbled to 2, 3 or 4 panics in `MustUnmarshal*`, the same class as today.
- **TestWALByteMix.** I diffed `logs/walsuite-patched.log` against `logs/v1/walsuite-base.log`.
  - The only outcome change is the 2427-image row, whose message changes from "unexpected block
    type 6" to "SnapDropType record without its magic". WRONG and the other counts are identical.
  - Other differences are protobuf text-format spacing and the "real-file cross-checks" count. That
    count varies between runs regardless of the patch: 52351, 52352, 52370 and 52364 across the
    four logs.
  - Caveat: the byte-mix images never contain a marker (only `RecordSnapshotDrop` writes one), so
    stale or garbled *real* markers are untested. I did not re-run the 60-minute suite.

## 5. Other
- **F1 (fix; latent, not reachable today): `RecordSnapshotDrop` trusts a stale `w.drop`.**
  - `w.drop` is set by every write-mode `ReadAll`, and nothing clears it on a later write.
  - `TestRevStaleDropAfterWrite`: `ReadAll`, then `SaveSnapshot(12)` + `Save(commit 12)`, then
    `RecordSnapshotDrop`. It writes `drop{5}` and leaves valid `[0]`: a valid, committed snapshot
    record is permanently dropped.
  - Bootstrap's order avoids this today. But `storage.MinimalEtcdVersion` does a runtime
    write-mode `Reopen`+`ReadAll`, possibly between the raft loop's `SaveSnap` and its `Save`, so
    the live WAL carries a non-nil `w.drop` that one stray call would turn into data loss.
  - Fix: set `w.drop = nil` in `Save`, `SaveSnapshot` and `cut`. Alternatively, have
    `RecordSnapshotDrop` refuse (return an error) when anything was written since `ReadAll`, or
    record the encoder offset at `ReadAll` and compare.
- **F2 (document): downgrade fails to start, it is not unsafe.** I ran the base binary
  (`etcd-base`, `TestRevDowngradeRead`) on a patched WAL that has a marker and a later commit 13.
  - Its `ValidSnapshotEntries` ignores type 6 and revives the dropped record: valid `0@0, 10@1`.
  - `ReadAll` at either start fails with "unexpected block type 6", so bootstrap logs Fatal and
    stops. It does not hit the panic.
  - Etcd's downgrade check (`MinimalEtcdVersion`) looks at entries only, so it would allow a
    downgrade that then cannot start until the marker's segments are purged.
  - Fix: say this in the commit message and design. If the fork is ever upstreamed, a WAL format or
    version gate is needed.
- **F3 (minor).** `tools/etcd-dump-logs -raw` prints "Unexpected WAL log type: 6" and continues.
  It should print the marker's commit. Other parsers are fine:
  - `repair.go` and `segmentContainsSnapshot` ignore unknown types;
  - `verifyRange` and `Unsaved` are handled (the `Unsaved` change is redundant, since a non-zero
    snapshot record always precedes the marker in the read from seg0, but harmless);
  - `robustness/report` is handled;
  - `etcdutl` and `verify.go` use `ValidSnapshotEntries`, the patched reader.
- **F4 (minor).**
  - `dropStart`'s error, an entry past the end of `alt`, makes bootstrap Fatal. It is unreachable
    under etcd's writes: entries are counted only when followed by a record, and the start's own
    `Save` ends in a state with commit >= start, which decides it. It is fine as defensive code.
  - Read mode: returns nil (`w.drop` set only when `tail != nil`). Write error: Fatal; the next start redoes it. OK.
- **Snapshot selection** (`recoverSnapshot`, `LatestSnapshotEntry`) uses the filtered `ValidSnapshotEntries`; `snapi`/`snapBefore` still count dropped records (conservative `ReleaseLockTo`). OK.

## 6. Runs (go1.27.3, in my copy)
- `TestRestartAfterDroppedSnapshotRecord`: PASS. Run 3: `valid 0@0,1@1, newest 1@1; ReadAll: hardstate{term 3 vote 0 commit 13} entries [2@1 .. 12@1 13@3]`, then `restarted: status {3 0 13}`.
- PASS: `TestSnapDrop*` (7), `TestOpenAtDroppedRecord`, all `TestReadAll*`, my `TestRev*` (6; `TestRevStaleDropAfterWrite` logs the F1 hazard rather than asserting it: records `[s0 h5 s10 s12 h12 d5]`, valid `[0]`).
- ok: `go test ./storage/wal/ -skip TestWALByteMix` (16s, my tests included); `go test ./etcdserver/ -run 'Bootstrap|CatchUp|WAL|Snapshot'` (19s).

**Before landing:** F1 (clear `w.drop` on any write, or make `RecordSnapshotDrop` refuse after one; turn `TestRevStaleDropAfterWrite` into an assertion) and F2 (document). Optional: F3, and byte-mix images that include real markers.
