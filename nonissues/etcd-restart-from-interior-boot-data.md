---
upstream: none
checked: 2026-12-10
links: [etcd-restart-from-index0-boot-data.md]
blocks-proof: no
---

# etcdserver: a restart from a crash image inside the boot window (0 < i < bootLen)

The question (#84 7579347796, F12's (A), step 1): a new cluster's member boots with one conf entry
per initial member, all committed in the bootstrap Ready. Its apply thread applies them one by one,
each `AddMember` in its own apply. The backend's batch timer can commit between two of them. A crash
after that commit and after the first `Save` leaves a synced WAL (the whole boot batch, commit
`bootLen`) beside a backend at consistent index `i`, `0 < i < bootLen`, whose `members` bucket holds
only the first `i` boot members. Does the restart recover, and how?

**Why not an issue:** it recovers, completing the boot batch. Checked at the fork
`upamanyus/etcd@94728676f` (go1.27.1, raft v3.7.0) with a passing test.

**What Go does** (the facts the proof's (A) relies on):
- `Finalize` → `cl.SetBackend` → `cl.Recover` → `UnsafeLoad` (`server/etcdserver/bootstrap.go:565-567`,
  `api/membership/cluster.go:262-266`): the in-memory members are the bucket's, the boot prefix.
- `NewServer` adds a transport peer per `cl.Members()` but itself (`server/etcdserver/server.go:434-437`):
  the prefix's peers only.
- raft restarts with the WAL's HardState (commit `bootLen`) and re-delivers the boot entries. The apply
  skips the backend for entries at or below consistent index `i` and applies the others
  (`server.go:1946-1952`): `applyConfChange` validates against the bucket (the member is absent), then
  `AddMember` (bucket and memory) and `transport.AddPeer` of a new peer (`server.go:2045-2089`).

`TestRestartFromInteriorBootData` (`etcd-restart-from-interior-boot-data/`, in `server/etcdserver/`, with
the helpers of `bootstrap_unsaved_applied_test.go` and `bootstrap_boot_index0_restart_test.go`):
- a three-member new cluster, the local member chosen to be the first boot entry (smallest id); batch
  timer and limit held off;
- the first `Save` is let through (synced), then the raft loop is held; the consistent indexer is wrapped
  so that, just before entry 2's apply, the backend commits (the batch timer firing there) and the apply
  thread is held; the data directory is copied (the crash image);
- the image: WAL not `Unsaved`, db at consistent index 1, `members` holding one member;
- the restart: HardState commit 3, last index 3; `Members()` right after `NewServer` (after `Recover`) is
  the prefix (the local member); the transport has no peer for the two others; after `Start`, entries 2
  and 3 are replayed: `Members()` is the full boot set, `AddPeer` ran once for each missing member, the
  transport has both peers, and the db's `members` bucket holds 3 members at consistent index 3.

```
$ go test ./etcdserver -run TestRestartFromInteriorBootData -count=1 -v
    boot members (entry order): [6361f1626ca3f1ef bb2404ef3cc47927 fe3c595fd2d149a0], local 6361f1626ca3f1ef
    crash image db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(0) key(0) lease(0) members(1) members_removed(0) meta(4) meta keys: [confState consistentIndexRaftTerm consistent_index term]
    crash image db: consistent index 1, term 1
    restart: WAL HardState term:1  vote:0  commit:3, last index 3
    members after Recover: [6361f1626ca3f1ef]
    members after replay: [6361f1626ca3f1ef bb2404ef3cc47927 fe3c595fd2d149a0]; AddPeer calls: [bb2404ef3cc47927 fe3c595fd2d149a0]
    restarted db: buckets: ... members(3) ... consistent index 3
--- PASS: TestRestartFromInteriorBootData (0.19s)
```

It passes five runs in a row (`-count=5`) with the two sibling tests.

## Proof

No. It is the Go fact behind F12's (A) (coordinator-E, #84 7579347796): a restart from an image at
`i < bootLen` starts from the boot prefix's members (`restModelAt … (min i bootLen)`), and the apply of the
remaining boot entries adds each missing member and peer (`applyConfChange.spec`'s new branch, over the
proved `Transport.AddPeer.spec`).
