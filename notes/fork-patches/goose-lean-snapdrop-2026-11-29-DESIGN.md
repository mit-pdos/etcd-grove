# Make a restart's drop of a dangling snapshot record permanent (fix (ii-a))

Fork branch `goose-lean-snapdrop/2026-11-29` (local only, never pushed) in
`/home/ubuntu/.claude-C/jobs/3ed02d4d/tmp/iia/etcd`, on `7de60dd3c109`
(`goose-lean-cut-flush/2026-11-29` = pin `fff4e9f06` + cut flush). It has two commits: `bf537f1`
(the fix) and `9b9cc33` (the review's F1-F3, see "Review" below). Patch:
`snapdrop.patch` (`git format-patch 7de60dd..HEAD`, both commits).

## The bug

`notes/fork-readall-clearing-panic.md` (wt-i3). The fork's `readAll` clears the entries read
before the start snapshot record when its index is above the commit saved before it (the fix of
`nonissues/etcd-wal-stale-entries-above-snapshot.md`). A received snapshot `10@1` whose `SaveSnap`
reached the WAL but whose `Save` did not (SIGKILL at `raftAfterSaveSnap`) leaves a *dangling*
record. The next restart leaves it out (`ValidSnapshotEntries`: 10 > commit 5), and raft restarts
from the log it had without it. That raft then commits 13, and its `Save(hs{commit 13})` makes the
old record valid again, because validity is "index <= the last commit": a property of the whole
WAL, not of the restart that judged it. The next restart opens at `10@1`. `readAll` clears 11 and
12 at the record (the commit before it is 5) and drops 13 (past the end, `discarded`). Then
`raft.RestartNode` panics with `state.commit 13 is out of range [10, 10]`.

The defect: a restart decides whether a record counts from what the WAL holds at that moment, and
the WAL keeps no trace of that decision. Fix (ii-a) (coordinator-E, #50) records it.

## The form chosen: a new WAL record type, `SnapDropType` (6)

A `SnapDropType` record's data is a magic prefix (`"\xffwal-snapdrop\x00"`) followed by the
hard state the restart read, in a state record's encoding. It means: *every snapshot record before this record whose index is above this hard state's
commit was dropped by a restart, and stays dropped.* Bootstrap writes it through a new
`WAL.RecordSnapshotDrop()` right after its `ReadAll`, before anything else is written, and only
when needed. It is needed when the WAL holds a snapshot record above the last commit that no
earlier `SnapDropType` record covers. The record is synced.

How each candidate fares, judged by what it changes:

| | WAL format | Repair | purge / ReleaseLockTo | apply loop's concurrent SaveSnapshot | ValidSnapshotEntries / bootstrap |
|---|---|---|---|---|---|
| **new record type (chosen)** | one new type. Old binaries refuse it ("unexpected block type 6"), as with any unknown type on a downgrade | none: Repair decodes records generically (only `CrcType` is special), and a torn marker is a torn tail like any other | none: the marker comes after the records it drops (same or later segment), so a purge never removes the marker before them. A marker whose records were purged drops nothing | none: it is written in bootstrap, before raft and the apply loop start, so no other writer exists | `validSnapshotEntries` filters at the marker (10 lines). Bootstrap gains one call |
| file beside the WAL (`wal/snapdrop`) | the records are untouched, but there is a second durable object with its own tmp+fsync+rename+dir-fsync protocol and crash states. `readWALNames`, `Exist`, `Discard` and Create's tmp-dir rename must all know it | must be kept consistent with a repaired (truncated) tail: the file can name a record the repair removed | it grows unless pruned, and purge (which deletes `*.wal`) does not know it. The record it names may be purged and later rewritten at the same index/term, so it would need positions, not names | none if written at restart only | reads a second file, and the file and the WAL can disagree after a crash between the two writes |
| reuse a state record | no new type | | | **ambiguous**: a cut repeats the old `w.state` after a `SaveSnapshot`, so "a state record with a lower commit after a snapshot record" occurs without any restart | would drop valid records |
| reuse a snapshot record (re-save the start, or a sentinel with term 0) | | | | **ambiguous**: the apply loop's own, lower snapshot is routinely written after a newer received one (`LatestSnapshotEntry`'s comment) | old readers take a sentinel for a real snapshot (`ErrSnapshotMismatch` at 10@0 vs 10@1) |
| a field in `walpb.Snapshot` (`dropped`) | protobuf schema change: regenerated `walpb`, re-translated by goose | | | | old readers silently take the marker for a snapshot record |

None of the existing record types can say "a restart happened here and dropped these" without
colliding with patterns the server already writes. A file adds a second durable object with its
own crash protocol. A new record type is the smallest change, and it keeps the decision inside the
WAL's single CRC-chained, ordered stream, which purge already removes in order.

**Why a commit threshold rather than the record's (index, term).** At the restart that drops,
exactly the records above the then-last commit are not valid snapshot entries. Naming that
threshold drops all of them, including one the read did not decode. It is also correct by
position: a record with the same index and term written *after* the marker still counts as usual.
That happens when the snapshot is received again, when `catchUpWithBackend` repeats its step, or
when the member takes its own snapshot at that index.

**Why a separate call and not inside `ReadAll`.** A first version wrote the marker inside the
write-mode `ReadAll`, and dropped a start record not followed by a covering hard state. It broke
five upstream WAL tests: `TestCut`, `TestRecoverAfterCut`, `TestSaveSnapshotCuts`,
`TestRestartAtSnapshotSavedBeforeReSentEntries` and `TestUpgradeOldNamedWAL`. These tests save
snapshot records with no hard state (commit 0), then `Open` at them. That is legal API use. The
invariant the marker relies on is etcd's, not the WAL package's: every `SaveSnapshot` is followed
by a hard state that covers it unless a crash intervened. The apply loop snapshots only after
`notifyc`, and the raft loop's `Save` follows its `SaveSnap`. So bootstrap, the caller that holds
that invariant, records the drop. `ReadAll` on a WAL without markers behaves exactly as before for
every caller.

## The change

1. `server/storage/wal/wal.go`
   - `SnapDropType` (6).
   - `validSnapshotEntries`: at a `SnapDropType` record, it removes the snapshots collected so far
     whose index is above the record's commit. The final "<= last commit" filter is unchanged.
   - `readAll`:
     - It records in `w.drop` the hard state read when the highest snapshot record since the last
       `SnapDropType` record is above the read's commit. Only in write mode, and only when the
       start matched.
     - It *undoes* the start record's clearing at a `SnapDropType` record that drops it. While the
       start record is above the commit before it and not yet covered by a state record with
       commit >= its index, the log without it is tracked beside the cleared one (`alt`). At a
       dropping marker, the log without it is restored and `match` resets, so that a later copy of
       the start snapshot can match; if there is none, the result is `ErrSnapshotNotFound`.
     - The undo is needed because the dropped copy can be the first record of the start's
       index/term that the read meets. Example (`TestSnapDropThenOwnSnapshotAtSameIndex`): `10@1`
       is dropped, the commit reaches 13, and the member's own snapshot `10@1` is saved and valid.
       The restart at `10@1` must read 11..13. With the marker but without the undo it reads `[]`,
       and raft panics the same way (ablation: the test fails with the undo disabled).
     - Without a marker nothing changes: a valid start is always covered.
   - `RecordSnapshotDrop()`: under `w.mu`, writes the `SnapDropType` record of `w.drop` and
     `sync()`s; it does nothing when `w.drop` is nil. `Save` (when it writes), `SaveSnapshot` and
     `cut` clear `w.drop` (review F1), so it records only a drop decided by the read right before it.
   - `unmarshalSnapDrop`: checks the magic. `readAll`, `validSnapshotEntries` and `verifyRange`
     fail on a type-6 record without it, as they did on any unknown type.
2. `unsaved.go`: a marker means a snapshot was saved, so `Unsaved` returns false.
3. `server/etcdserver/bootstrap.go` (`openWALFromSnapshot`): `w.RecordSnapshotDrop()` after a
   successful `ReadAll`, and `Fatal` on its error.
4. `tests/robustness/report/wal.go`: accepts the type. `tools/etcd-dump-logs -raw` prints
   `SnapDrop: snapshots above commit N dropped (HardState: ...)` (review F3; `wal.UnmarshalSnapDrop`
   is exported for it).

Unchanged: `Repair`, `cut`, `ReleaseLockTo`, `SaveSnapshot`, `Save`, `catchUpWithBackend`. Dropped
records still count in `w.snapi`, so cuts name files above them. That is conservative, and it
matches the Lean `walLastIdx`, which folds over every snapshot record.

## Crash points

- **Kill or power loss before the marker is written or durable.** The marker is the first thing
  written after `ReadAll`. The image is the WAL the earlier crash left. The next restart sees the
  same dangling record above the same commit and writes the marker again, so it is idempotent.
  Test: `TestSnapDropLostIsWrittenAgain` (marker zeroed).
- **Torn marker** (power loss mid-record). It is a torn last record: the write-mode read fails
  with `io.ErrUnexpectedEOF`, bootstrap's `Repair` truncates it, and the read after that writes it
  again. Test: `TestSnapDropTornIsRepairedAndWrittenAgain`.
- **Kill after the marker is durable.** The next restart sees the marker after the record and
  writes no second marker (`snapSinceDrop` resets at a marker). Test: `TestSnapDropIsPermanent`.
- **Later Saves commit past the record.** The record stays dropped. Tests:
  `TestSnapDropIsPermanent`, `TestRestartAfterDroppedSnapshotRecord`.
- **Repeated drops.** Each restart that finds a new dangling record writes its own marker, and
  earlier markers keep their drops. Test: `TestSnapDropRepeated`.
- **Purge.** A marker is in the same segment as the records it drops or a later one. Purge removes
  segments oldest first, so a purge never leaves a dropped record without its marker. A marker whose
  records were purged filters nothing. Test: `TestSnapDropAfterPurge` (the record ends segment 0,
  its marker is in segment 1, segment 0 is removed).
- **Can a dangling record sit before the segment the restart opens, so `ReadAll` misses it?** Not
  at the first restart after the crash:
  - the start `s` is valid, so its index is at most the commit, which is below the dangling `d`;
  - every segment created after `d` is named above `max(enti, snapi) >= d > s`;
  - so the segment `Open` starts in (the last one named <= `s`) is at or before `d`'s segment.

  Even if it were missed, the threshold drops every earlier record above `c`, read or not.
- **Stale-tail case.** The clearing still fires when the received snapshot's `Save` follows
  (`TestReadAllDropsEntriesAReceivedSnapshotDiscards`, `...AboveReceivedSnapshotTheWALMatches`).
  When the record is dropped at a restart and the snapshot is then received and saved again, the
  dropped copy is undone at the marker and the second copy clears
  (`TestSnapDropThenReceivedAgainStillClears`).
- **`catchUpWithBackend`** writes `SaveSnapshot(ci)` and then the hard state, after `ReadAll` and
  the marker. A crash between the two leaves a dangling record. The next start drops it (with a
  marker) and repeats its step, and the new copy counts.
- **Explicit `Open` at a dropped record** (tools, tests): `ErrSnapshotNotFound`, with the entries
  of the log without it. Test: `TestOpenAtDroppedRecord`. `ReadAll` alone writes nothing.
- **WALs that an unpatched binary already let reach the bad state** (record revived, no marker) are
  not repaired: the fix prevents the state, it does not undo it.
- **The type field is outside the CRC** (`nonissues/etcd-wal-record-type-outside-crc.md`).
  - The second version wrote the bare hard state as the marker's data. `TestWALByteMix`'s synthetic
    stale-byte images showed the cost: 2427 images where a stale byte makes a record's type 6 used
    to fail ("unexpected block type 6"). With type 6 accepted, they gave 231 more WRONG outcomes
    (stale-shifted WRONG 3705 -> 3936) and 2181 more ok-nonprefix (`logs/v2/walsuite-patched.log`
    against `logs/v1/walsuite-base.log`).
  - Hence the magic prefix. The data is CRC-covered and its leading 0xff is no protobuf tag, so a
    type byte garbled into 6 fails the read as before.
  - The reverse case is unchanged in kind: a garbled 6 -> 3 makes `MustUnmarshalState` panic on the
    magic, as a garbled type does for the existing types.

## Evidence

All runs use go1.27.3. Logs are in `logs/` for the final version, `logs/v2/` for the version without the magic, and `logs/v1/` for the first version (marker inside `ReadAll`; `logs/v1/walsuite-base.log` is the suite at `7de60dd`).

1. **Reproduction ported into the fork**: `server/storage/wal/snapdrop_restart_test.go`,
   `TestRestartAfterDroppedSnapshotRecord`. It is the program of
   `examples/axiomcx/readallclearpanic` over the fork's own raft dependency (upstream v3.7.0) and
   bootstrap's restart steps, plus `RecordSnapshotDrop`. Each phase runs in a child process, and a
   crash is a SIGKILL.
   - At `7de60dd`, without the fix (`baseline-repro.txt`):
     ```
     == run3 (exit: exit status 2)
       | bootstrap: valid records 0@0,1@1,10@1, newest 10@1; ReadAll: hardstate{term 3 vote 0 commit 13} entries []
       | MemoryStorage: first 11 last 10; raft.RestartNode...
       | panic: 1 state.commit 13 is out of range [10, 10] [recovered, repanicked]
     ```
   - With the fix (`patched-repro.txt`):
     ```
     == run3 (exit: <nil>)
       | bootstrap: valid records 0@0,1@1, newest 1@1; ReadAll: hardstate{term 3 vote 0 commit 13} entries [2@1 .. 12@1 13@3]
       | restarted: status {3 0 13}
     --- PASS: TestRestartAfterDroppedSnapshotRecord
     ```
     Commit is 13, and the log holds 11@1 12@1 13@3 above 10.
2. **Stale-tail and ReadAll tests**: `TestReadAllDropsEntriesAReceivedSnapshotDiscards`,
   `TestReadAllDropsEntriesAboveReceivedSnapshotTheWALMatches`,
   `TestReadAllTruncatesAtEntryBelowStart`, `TestReadAllRestoresState`,
   `TestReadAllKeepsEntriesAboveOwnSnapshot` and the other `TestReadAll*` tests pass. So do the new
   tests `TestSnapDrop{IsPermanent,LostIsWrittenAgain,TornIsRepairedAndWrittenAgain,Repeated,
   ThenReceivedAgainStillClears,ThenOwnSnapshotAtSameIndex,AfterPurge}` and
   `TestOpenAtDroppedRecord`.
3. **Full WAL suite** (`go test ./storage/wal/...`, about 60 min) and server tests: every test passes except `TestWALByteMix`, which fails by design, as at the pin
   (`notes/wal-fsext-fork/README.md`). Its outcome table is identical to `7de60dd`'s
   (`logs/walsuite-patched.log` against `logs/v1/walsuite-base.log`) except for one row: the 2427
   images whose stale type byte is 6 fail with "SnapDropType record without its magic" instead of
   "unexpected block type 6". Same counts, and WRONG stays at 3705. The first version also failed
   `TestCut`, `TestRecoverAfterCut`, `TestSaveSnapshotCuts`,
   `TestRestartAtSnapshotSavedBeforeReSentEntries` and `TestUpgradeOldNamedWAL`, which is why the
   write moved out of `ReadAll`.

   `go test ./etcdserver/ ./storage/` (all of `etcdserver`, the bootstrap tests included): ok.
   `etcdutl/...`: ok.
4. **WAL tester** (etcd-grove `examples/etcd/wal`, `TestRobust`; copies from wt-i3 in `tester*/`;
   the patched fork through a `go.mod` replace of `server/v3`). The runs follow the notes'
   `-model posix -fz -fn` (`notes/wal-units/tester.md`); `/shared/tmp/w1-c/` was not readable.
   The tester's `restartRead` mirrors bootstrap, so it gains the `RecordSnapshotDrop` call.
   - **With the unchanged reference `ref.go`, the patched fork diverges, as expected.** `p-posix`
     (100 chains): 2 violations, chains 28 and 40; the baseline over the same chains has 0. In chain
     28 (`logs/v2/p-c28-debug.txt`):
     - the history has `hs17 snap21` (dangling) and the restart's marker, then
       `snap14 save(... hs17) snap16 save(e23..e26, hs23)`;
     - the reference keeps `snap21` (21 <= 23) and expects `base 21`, entries 22..26;
     - the fork drops it and reads `base 16`, entries 17..26.

     The reference does not know about drops. The fork's read is the log raft restarted with.
     (The first version hit the same divergence in `p-kill`, chain 20.)
   - **With the reference taught drops** (`tester-ref-drop.diff`: `walOp.drop`, `dropped`/
     `needsDrop`, a restart appends `drop(lastHS)` to each candidate image that needs one; that is
     the Lean sketch below transliterated): 0 violations.

     | run | chains | incarnations | restarts checked ok | violations |
     |---|---|---|---|---|
     | posix | 100 | 687 | 578 | 0 |
     | posix -target | 100 | 673 | 554 | 0 |
     | kill -target | 60 | 420 | 360 | 0 |
     | posix -killpl 0.5 -killtarget (kill, then power loss on the kill image) | 60 | 417 | 352 | 0 (105 kill-then-power-loss crashes; baseline fork + old ref: same, 0) |
5. **Ablation**: with the undo at the marker disabled, `TestSnapDropThenOwnSnapshotAtSameIndex`
   fails (reads `[]` instead of 11..13).

## Review (independent, `rev-snapdrop/review.md`: SOUND WITH FIXES) and the fixes (`9b9cc33`)

- **F1 (must fix; latent, not reachable through bootstrap).** `w.drop` was set by every write-mode
  `ReadAll` and never cleared. The reviewer's `TestRevStaleDropAfterWrite` ran `ReadAll`, then
  `SaveSnapshot(12)` and `Save(commit 12)`, then `RecordSnapshotDrop`. It wrote `drop{commit 5}`
  and permanently dropped the valid record 12 (valid `[0]`). `storage.MinimalEtcdVersion`'s runtime
  write-mode `Reopen`+`ReadAll` leaves such a `w.drop` on a live WAL.
  - Fix: `Save` (past its nothing-to-write shortcut), `SaveSnapshot` and `cut` set `w.drop = nil`.
  - New test: `TestRecordSnapshotDropAfterWriteWritesNothing`, with subtests for SaveSnapshot+Save,
    SaveSnapshot alone and Save alone. It asserts no marker and valid `[0 10 12]`, `[0 3]`,
    `[0 10]`.
  - Without the clearing, all three subtests fail (marker written, valid `[0]`); with it they pass.
  - `TestRecordSnapshotDropOnce` covers a second call writing nothing.
- **F2 (document).** A binary without `SnapDropType` (upstream etcd, or the fork before this change)
  refuses a WAL holding one. Its `ValidSnapshotEntries` ignores type 6 (and so revives the dropped
  record), but its `ReadAll` fails with "unexpected block type 6", so bootstrap logs Fatal and the
  member does not start: no panic, no wrong read.
  - etcd's downgrade check (`MinimalEtcdVersion`) looks only at entries, so it allows the downgrade.
  - Operator guidance, now in the `SnapDropType` comment and the commit message: a downgrade across
    this change is unsupported. It works again only once the segments holding `SnapDropType`
    records are purged (after a snapshot above them, `ReleaseLockTo` and the WAL purge), or after
    the member is removed and re-added with a fresh data directory.
  - This is a fork-only change. Upstreaming it would need a WAL format or version gate.
- **F3 (minor).** Fixed: `etcd-dump-logs -raw` prints the record (`Test_printRecSnapDrop`).
  `Test_readRaw` fails at `7de60dd` too (the fork's state record after entries prints a `HardState:`
  line the golden file lacks), so it is unrelated.
- **F4 (minor, no change).** `dropStart`'s error is unreachable under etcd's writes; it is kept as a
  defensive check.

Re-runs after `9b9cc33` (logs in `logs/v4-*`, `logs/r-posix.log`):
- `TestRestartAfterDroppedSnapshotRecord`, `TestSnapDrop*` (7), `TestOpenAtDroppedRecord`,
  `TestRecordSnapshotDrop*` (2) and every `TestReadAll*`: PASS.
- `go test ./storage/wal/ -skip TestWALByteMix`: ok (18s).
- `go test ./etcdserver/ -run 'Bootstrap|CatchUp|WAL|Snapshot'`: ok.
- `tools/etcd-dump-logs`: identical results to `7de60dd`, plus the new test passing.
- WAL tester, posix, 100 chains, drop-aware reference: 687 incarnations, 578 restarts checked ok, 0 violations.

## What the Lean WAL contract has to learn

The trusted text today (etcd-grove `lean`: `Proof/go_etcd_io/etcd/server/v3/storage/WalHist.lean`,
`WalDisk.lean`, `WalOps.lean`; `WalApi.lean` and `WalRecs*` in etcdserver):

```lean
inductive WalOpG (E : Type) | save (h : HardStateM) (es : List E) | snap (m : SnapshotMetadataM) (al : …)
/-- every Save/SaveSnapshot since Create … A cut, Close, Release and a restart's read add nothing. -/
abbrev WalHist := List WalOp
def walKeep (c : Nat) : WalOp → Bool | .snap m _ => m.Index ≤ c | .save _ _ => true
def walRead (I : WalHist) := walFoldChkFrom walFresh (I.filter (walKeep (walLastHS I).Commit))
def walValidSnaps (I) (k) := … (I.drop k).filterMap (.snap m _ => if m.Index ≤ lastCommit then …)
```

After (sketch):

```lean
inductive WalOpG (E : Type)
  | save (h : HardStateM) (es : List E) | snap (m : SnapshotMetadataM) (al : …)
  | drop (h : HardStateM)        -- SnapDropType: RecordSnapshotDrop's record (the hard state read)

/-- … every Save/SaveSnapshot since Create, and every RecordSnapshotDrop record, in record order.
A cut, Close, Release and ReadAll add nothing. -/
abbrev WalHist := List WalOp

/-- The snapshot record at position i is dropped: a later drop record's commit is below its index. -/
def walDropped (I : WalHist) (i : Nat) : Prop :=
  ∃ m al, I[i]? = some (.snap m al) ∧ ∃ j > i, ∃ h, I[j]? = some (.drop h) ∧ h.Commit < m.Index

/-- The live history: dropped snapshot records and drop records removed. -/
def walLive (I : WalHist) : WalHist := …   -- filter by position

def walRead (I) := walFoldChkFrom walFresh ((walLive I).filter (walKeep (walLastHS I).Commit))
def walReadFrom (I) (k) := … ((walLive' I k)) …  -- the purge is of I's positions; a drop record
                                                -- is never before the records it drops
def walValidSnaps (I) (k) := … live snapshot records of I.drop k at or below the last commit …
/-- RecordSnapshotDrop writes: a snapshot record after the last drop record is above the last commit -/
def walNeedsDrop (I : WalHist) : Prop :=
  ∃ m al, .snap m al ∈ walSinceLastDrop I ∧ (walLastHS I).Commit < m.Index
```

`walLastHS`, `walFoldChkFrom` and `readEnt` ignore `.drop`: it carries no hard-state change and no
entries. `walLastIdx` keeps counting every snapshot record, dropped ones too. `walCutPos`: no cut
follows a drop record directly, so it is unchanged. The tester's `ref.go` changes the same way
(`tester-ref-drop.diff`), and that version passed the differential runs above.

Specs:
- **`ReadAll`** (write mode): its read is `walReadAt` over the live history. On a history without
  drop records this is today's read. Its post also gives `w.drop = some (walLastHS I)` iff
  `walNeedsDrop I`. No history change.
- **`RecordSnapshotDrop`** (new spec, a trust-boundary-free Go function like `Save`): the history
  becomes `I ++ [.drop (walLastHS I)]` when `walNeedsDrop I` and nothing was written since the
  `ReadAll`, else it stays `I`. In the WAL's own state, the `drop` field the read set is cleared
  by every write. The synced mark is
  the history's length. During the call the crash image is `walImg` of either history; a torn
  marker gives the image without it after `Repair`.
- **`ValidSnapshotEntries`**: over `walLive`.
- **bootstrap** (`openWALFromSnapshot`'s proof): one more call. Its fact: `walRead (I ++ [drop])
  = walRead I` when the drop covers only invalid records (records above the commit are already
  filtered at that restart). So the restart's state is unchanged; only the history's future
  changes.
- **What it buys** for row 3 (`rnRestartAllocK_dangling`): after the restart that drops `10@1`, the
  history has `.drop {commit 5}` after it, so `walRead` of every extension (a later commit 13)
  keeps the record out. The crash read stays the log raft has, and `walCommitLe`/`ImgOk` survive
  `rnDurK_save.law` (R3-38's obstacle). The obligation moves to the restart: raft's restarted state
  is `walRead I`, the same as `walRead (I ++ [drop])`.
