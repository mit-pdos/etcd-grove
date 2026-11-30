# The fork's `ReadAll` clearing panics raft's restart after a reachable crash-restart sequence

Found 2026-11-29 in row 3's crash-restart proof (`notes/axiom-review/row3-reader-packet.md`, R3-38), reproduced
end to end the same day. A bug in **this project's etcd fork**, not upstream: per `issues/README.md`, it goes in
`notes/`, not `issues/` or `nonissues/`.

## The code

The fork's `ReadAll` (`server/storage/wal/wal.go`, `readAll`, at the etcd pin of `etc/goose.py`) clears the entries
read so far when it reaches a snapshot record above the commit saved before it:

```go
if snap.GetIndex() > state.GetCommit() { ents = ents[:0] }
```

It came with fork commits `6293455e0` / `ce3dbc097` (2026-11-03, `notes/restart-plan.md`), the fix of
`nonissues/etcd-wal-stale-entries-above-snapshot.md`: after a received snapshot at `k`, upstream's `ReadAll` still
returns the stale old-term entries above `k` that the snapshot discarded. Upstream etcd v3.7.2 has no clearing.

## The trace

Five voters `{1..5}`. `F = 1` is the follower that crashes.

0. **Term 1.** Leader 2 replicates `1..12@1` to F; F learns commit 5. F's WAL: snapshot record `1@1`, entries
   `2..12@1`, HardState `{term 1, commit 5}`. Entries `8..12@1` reached only F and 2. Nodes 3, 4 and 5 hold `1..7@1`.
1. **Term 2.** Node 3 is elected by `{3,4,5}`, appends `8..10@2` and sends them to F (`MsgApp`, prev `7@1`). Raft
   overwrites F's **unstable** log from 8. The entries are not yet in a `Ready` that etcd has taken. etcd's node keeps
   stepping `recvc` messages while the raft loop is still processing the previous `Ready`.
2. **Term 3.** Node 2 is elected by `{2,4,5}`: its log `1..12@1` is more up to date than 4's and 5's. It replicates to
   4 and 5 and commits `13@3`, so `1..12@1` are committed. It applies, takes its own snapshot at 10 and compacts. F's
   Next stays at or below 10, because F rejected 2's probes while its unstable log held 3's entries. 2 then sends F
   the snapshot `10@1`.
3. **F restores.** `raft.restore` checks `matchTerm(10, 1)` against the unstable log, which has term 2 at 10, so the
   check fails and raft restores. The `Ready` holds snapshot `10@1`, HardState `{3,0,10}` and no entries. F's
   **durable** log already has `10@1`, so the snapshot matches it.
4. **First crash.** etcd's raft loop runs `SaveSnap(10@1)` (the WAL record only, synced). F is SIGKILLed before the
   `Save` of the hard state, at etcd's own gofail point `raftAfterSaveSnap`.
5. **First restart.** The record is dropped because 10 > commit 5. F reads `2..12@1`, commit 5, and its term at 10
   is 1, the dangling record's.
6. Leader 2 gets the snapshot report and probes from Next = 11. It sends `MsgApp` with prev `10@1` and entries
   `11@1 12@1 13@3`, commit 13. F appends and saves `Save(hs{3,0,13}, [13@3])` (synced).
7. **Second crash.** F is SIGKILLed.
8. **Second restart.** The record `10@1` is now valid, because 10 ≤ 13. `wal.Open` opens the WAL at it. `ReadAll`
   reaches the record with commit 5 saved before it, and 10 > 5, so it clears `11@1 12@1` and sets `discarded`. Then
   it reads `13@3`, which is one past the end of the now-empty list. Under `discarded` the fork's reader drops such
   an entry instead of reporting it as an error (its comment: "a restart before the hard state after the snapshot was
   saved rebuilds raft's log without it"). Last, it reads the HardState `{3,0,13}`. The result is base 10,
   commit 13, no entries. `MemoryStorage` has first index 11 and last index 10. `raft.RestartNode` then panics in
   `loadState`: **`1 state.commit 13 is out of range [10, 10]`**.

The backend's consistent index is at most 13, the WAL's commit. So bootstrap's `catchUpWithBackend` does nothing at
either restart.

A commit-only variant goes through the same path: the leader commits 11 without a new entry, and the restart panics
with "state.commit 11 is out of range [10, 10]". The WAL half of that variant is `examples/axiomcx/row3reader`,
`TestDanglingSnapMatchRevived`.

## Reproduction

`examples/axiomcx/readallclearpanic/readallclearpanic_test.go` uses the real raft (`fab00c062c52`), the fork's WAL at
the pins of `examples/go.mod`, and bootstrap's restart steps: `ValidSnapshotEntries`, the record of highest index,
`wal.Open`, `ReadAll`, `MemoryStorage`, then `RawNode` / `RestartNode`. Each phase runs in a child process, and a crash
is the child sending itself SIGKILL. The test **passes** when the last restart panics with that message, so it asserts
the bug.

```
cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/readallclearpanic/ -v
```

The output at the pin (2026-11-29, go1.27.3), with raft's log lines shortened:

```
== init (exit: <nil>)
== run1 (exit: signal: killed)
  | bootstrap: valid records 0@0,1@1, newest 1@1; ReadAll: hardstate{term 1 vote 2 commit 5} entries [2@1 .. 12@1]
  | found conflict at index 8 [existing term: 1, conflicting term: 2]; replace the unstable entries from index 8
  | stepped MsgApp(term 2, prev 7@1, 8..10@2, commit 5): status term 2 commit 5
  | log [committed=5, ..., unstable.offset=8, len(unstable.Entries)=3] starts to restore snapshot [index: 10, term: 1]
  | stepped MsgSnap(term 3, 10@1): status term 3 commit 10
  | Ready: snapshot 10@1, hardstate{term 3 vote 0 commit 10}, entries [], committed []
  | SaveSnap done; SIGKILL before Save
== run2 (exit: signal: killed)
  | bootstrap: valid records 0@0,1@1, newest 1@1; ReadAll: hardstate{term 1 vote 2 commit 5} entries [2@1 .. 12@1]
  | stepped MsgApp(term 3, prev 10@1, [11@1 12@1 13@3], commit 13): status term 3 commit 13
  | Ready: snapshot 0@0, hardstate{term 3 vote 0 commit 13}, entries [13@3], committed [6@1 .. 13@3]
  | Save done (synced); SIGKILL
== run3 (exit: exit status 2)
  | bootstrap: valid records 0@0,1@1,10@1, newest 10@1; ReadAll: hardstate{term 3 vote 0 commit 13} entries []
  | MemoryStorage: first 11 last 10; raft.RestartNode...
  | panic: 1 state.commit 13 is out of range [10, 10] [recovered, repanicked]
--- PASS: TestReadAllClearingPanicsOnRestart (0.09s)
```

## Why upstream is fine

The upstream comparison is in `upstream_main.go.txt`, `upstream_variant.go.txt`, `upstream_go.mod.txt` and
`upstream_go.sum.txt` in the same directory. They are not built; the header of `upstream_main.go.txt` says how to run
them. They use etcd server v3.7.2 and raft v3.7.0: `SaveSnap` writes the snap file and then the WAL record, and
`recoverSnapshot` takes the last valid record. Upstream's `ReadAll` does not clear. Its last restart reads
`11@1 12@1 13@3` and raft restarts at term 3, commit 13, with no panic. The dangling record is harmless upstream:
F's entry at 10 is the committed one, so either read is a compaction of the same durable log.

## Why `lean` is unaffected

No theorem on `lean` has a crash. The restarts there (`bootstrap.wp_proofRestart`, `bootstrap.specRestart`) start
from a graceful stop's image, and their pre excludes the crash image of step 8. Only row 3's crash-restart line
(branch `row3-dangling-i3/2026-11-29`) reaches this state.

## What it blocks

It blocks row 3's crash restart. The line's last `sorry`, `rnRestartAllocK_dangling`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvWalCrashSteps.lean`), sits on it. At step 6, no invariant that the
allocation can establish survives `rnDurK_save.law`: the new prefix's crash read fails `walCommitLe` and `ImgOk`
(R3-38). The `sorry` therefore hides a reachable panic of the modelled fork, not just a proof gap.

## Fix options

- **(iv) Revert the clearing: no.** The clearing fixes the stale-tail bug
  (`nonissues/etcd-wal-stale-entries-above-snapshot.md`), and that bug happens with both records written: a `SaveSnap`
  and its `Save` with no crash.
- **(i) One synced write for the received snapshot's `SaveSnap` and its `Save` (R3-34 option 3).** This alone is not
  crash-atomic: the two are separate WAL records, so a torn tail can still keep the snapshot record without the
  HardState unless the reader also treats them as a unit.
- **(ii-a) Make the drop permanent: proposed, pending the coordinator's decision (#50, comment 7260316046).** The
  restart that drops a dangling snapshot record writes a durable marker for it, and `ReadAll` and
  `ValidSnapshotEntries` skip marked records. The record then never revives (step 8 opens at `1@1` and reads
  `2..12@1 13@3`). The clearing still applies to a record its own generation's `Save` covered. No condition local to
  the record can separate the two cases (R3-38 (ii)); the marker records the restart that the local view lacks.
- (iii) from R3-38, a bootstrap exit on commit > last index, turns the panic into a safe exit. But the member never
  comes back, and the Lean invariant would still need a failing-read case.
