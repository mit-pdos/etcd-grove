---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver: before a member's first WAL `Save`, `member/snap` holds only `.touch` and `db`

The suspicion (#92, the robust proof's gap 4): a fresh member's snapshot receive (rafthttp's
`snapshotHandler` → `Snapshotter.SaveDBFrom`, which links `<index>.snap.db` through a `tmp*` file)
could run before the member's first WAL `Save`. A crash in between would leave a `*.snap.db` in the
snapshot directory of a member whose WAL is unsaved. The next start discards such a WAL as a first
start, and `bootstrapSnapshot`'s `RemoveMatchFile`s do not remove a `*.snap.db`.

**Why not an issue:** the state cannot be reached. And if it were, the next boot handles every
such leftover correctly. Checked at the fork `upamanyus/etcd@94728676f` (go1.26.0, raft v3.7.0) by
reading the code and with three passing tests (the third, 2026-12-10, at go1.27.1) (no failing test exists).

**How (the writers of `member/snap` and when they can run):**
- **A snapshot receive** writes `tmp*` and `<i>.snap.db` (`server/etcdserver/api/snap/db.go:39-99`).
  - It runs only for a `MsgSnap` sent to the member, and only a leader sends one.
  - A leader sends one to a peer only after a response from it:
    - a new peer's progress starts at `Next = lastIndex` (raft `confchange/confchange.go:263`), and
      a new leader's at `lastIndex + 1`;
    - in probe state, the one `MsgApp` pauses the flow until a `MsgHeartbeatResp` or `MsgAppResp`
      arrives (raft `raft.go:1596`, `tracker/progress.go:211/252`);
    - so the snapshot fallback (`raft.go:625-629`) needs the peer's rejection first.
  - etcd sends a follower's messages only after saving their Ready (`server/etcdserver/raft.go`:
    `storage.Save` at :276, the follower's `transport.Send` at :341; only a leader sends first,
    :260-262). The Save that first changes the hard state is synced (`storage/wal/wal.go:1513`,
    `raft.MustSync`).
  - The first message a fresh member answers changes its term, so that Save writes a hard state and
    the WAL is no longer `Unsaved`. A pre-vote answer changes no term, but it does not touch the
    leader's progress for the member.
  - `TestNoSnapshotBeforeResponse` (`etcd-snapdir-prebirth-leftovers/nosnap_test.go`, in a
    package under `server/etcdserver/`):
    - a leader adds a member that never answers, then appends, compacts its whole log after every
      round, and heartbeats for 200 rounds;
    - it sends that member 201 messages and no `MsgSnap`;
    - the control: one rejection from the member and the next Ready holds a `MsgSnap`.
- **The leader's progress is per member ID, not per incarnation.** Once the ID has answered, a
  later compaction makes the leader send it a `MsgSnap` with no further message from it:
  - rafthttp reports the failed stream (`ReportUnreachable`);
  - the leader's progress goes from replicate to probe at `Match + 1`, unpaused (raft
    `raft.go:1644-1649`, `tracker/progress.go:121-122`);
  - the next append finds `Match` compacted and sends a snapshot (raft `raft.go:625-629`).

  `TestSnapshotNeedsResponseFromID` (`etcd-snapdir-prebirth-leftovers/reincarnation_test.go`)
  checks this. So a receive before a member's first `Save` needs an earlier incarnation of the same
  ID that answered, and that answer followed the earlier incarnation's first synced `Save`. Its WAL
  survives any crash, so the next start is a restart, not a first start. The ID cannot come back
  any other way:
  - a member added at runtime gets an ID hashed with the add's time
    (`api/v3rpc/member.go:52-54`, `membership/member.go:63-71`);
  - a removed ID cannot be added again (`membership/cluster.go:315`, `ErrIDRemoved`);
  - the initial members' IDs (no time, `membership/cluster.go:84`) and a joining member's (taken
    from the existing cluster by peer URLs, `membership/cluster.go:769`) are fixed by the
    configuration.

  Only **losing the data directory** and starting again under the same ID reaches a first start
  with a received `<index>.snap.db` in `member/snap`. That is outside the crash model (durable
  data survives), and etcd's runtime-reconfiguration guide asks for remove-and-re-add there.
- **The snapshotter's `.snap` files and the server's snapshots:**
  - raft's `SaveSnap` runs for a Ready holding a received snapshot, so after the above;
  - `triggerSnapshot` runs after `<-apply.notifyc`, which the raft loop signals after the Save.
- **A defragmentation's `db.tmp.*`** (`server/storage/backend/backend.go:519`) needs a client
  `Defragment`. Client serving starts only after `ReadyNotify` (`server/embed/serve.go:133-137`),
  which closes when the member's own publish entry is applied (`server/etcdserver/server.go:1865`).
  That entry is proposed through raft, after the member has known a leader, so after a Ready with
  a hard state was saved.
- **Peer and client traffic before `NewServer` returns:** none. `StartEtcd` serves peers and clients
  after `NewServer` and `Start` (`server/embed/etcd.go:262-286`).

**And if a leftover were there** (`TestBootFreshSnapDirLeftovers`,
`etcd-snapdir-prebirth-leftovers/snapleft_test.go`, in `server/embed/`):
- the setup: `member/snap` holds `.touch`, `tmp123456`, `db.tmp.789` and
  `0000000000000005.snap.db`, and there is no WAL;
- the boot succeeds, `RemoveMatchFile` removes `tmp*` and `db.tmp*` (`bootstrap.go:223-266`), and a
  put and a range work;
- the `*.snap.db` stays (`releaseSnapDBs` removes it later, after the first snapshot), and nothing
  reads it before then:
  - `OpenSnapshotBackend` runs only for a received snapshot that raft applies, so after birth;
  - a later receive of index 5 keeps the file and discards its own copy (`SaveDBFrom` links,
    never replaces: `api/snap/db.go`, `os.Link` with its `ErrExist` branch);
  - the recovery then uses it only if its consistent index reaches the snapshot's
    (`RecoverSnapshotBackend`).

  In the data-loss case above, the kept file is the same cluster's database for that index (a
  leader's backend when it sent the snapshot, consistent index at or above the index), and the
  entries after the index are replayed, skipping those at or below its consistent index. So it
  is not misused either.

```
$ go test ./etcdserver/snaplefttest -run TestNoSnapshotBeforeResponse -v
    nosnap_test.go:117: 201 messages to the silent member, none a MsgSnap
--- PASS: TestNoSnapshotBeforeResponse (0.01s)
$ go test ./etcdserver/snaplefttest -run TestSnapshotNeedsResponseFromID -v
    reincarnation_test.go:81: 1 MsgSnap to member 2 with no message from it since its first incarnation's answer
--- PASS: TestSnapshotNeedsResponseFromID (0.00s)
$ go test ./embed -run TestBootFreshSnapDirLeftovers -v
    snapleft_test.go:59: member/snap after boot: 0000000000000005.snap.db
    snapleft_test.go:59: member/snap after boot: db
--- PASS: TestBootFreshSnapDirLeftovers (1.09s)
```

## Proof

(#92 P21's condition, 2026-12-10) P21's crash story admits a received, uncertified `.snap.db`
before birth. That is weaker than this file's fact, and consistent with it: the fact holds within
the crash model, and the story also covers the data-loss case above, which Go handles.

No. The proof does not need it to be false. It is the Go fact behind a proof gap: after a crash of
a first start that carved the snapshot directory, the robust data store's raw directory
(`snapCrash.snapDirRawNA`, whose `dirR` constrains the claim's other names only by "no
subdirectory" and their length) does not record that only `.touch` and `db` are there, which
`bootstrapSnapshot.spec`'s `.lent` arm needs at a found directory (`bootSnapPre`). Open item of the
snapshot step's spine case (`robust/SCAFFOLD.md`, owner: the snapshot step's author).
