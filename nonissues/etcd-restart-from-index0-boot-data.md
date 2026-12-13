---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver: a restart from a synced first Save beside index-0 boot data

The question (#84 7578428121, condition (A) step 1; F12's Q1): on a member's first start, the first `Save` is synced
(`server/etcdserver/raft.go:276`) usually before the backend's batch timer (`defaultBatchInterval`, 100 ms,
`server/storage/backend/backend.go:38`) commits the bootstrap conf apply at consistent index >= 1. A crash there
leaves a saved WAL beside a backend at consistent index 0, holding NewServer's bucket creations (or, as the model
allows, only some of them: meta, maybe members, maybe no lease, auth, alarm or key bucket, no `term` key). Does the
restart from it boot and serve?

**Why not an issue:** it does. The restart takes the restart branch at consistent index 0, replays the WAL, applies
every entry to the backend, and re-creates every missing bucket with `CreateBucketIfNotExists`. Checked at the fork
`upamanyus/etcd@94728676f` (go1.27.1, raft v3.7.0) by reading the code and with a passing test (no failing test
exists).

**How it is reached:**
- The raft loop hands the bootstrap Ready's committed entries to the apply thread (`applyc <- ap`,
  `server/etcdserver/raft.go:252`), then saves the Ready synchronously (`r.storage.Save`, `:276`).
- The conf apply's writes sit in the backend's batch until the timer (`backend.go:38`) or the batch limit commits
  them. Nothing on the apply path forces a commit here.
- So a crash after the Save and before that commit leaves a saved WAL (HardState term 1, commit 1, the conf entry)
  beside a backend at consistent index 0.

**What the backend holds then:** every bucket. NewServer commits its bucket creations itself, with `ForceCommit`s,
before `Start` (so before the first Save):
- meta, `bootstrap.go:319`;
- members, members_removed and cluster, `bootstrap.go:565` → `cluster.go:249`;
- lease, `lessor.go:812`, committed at `:834`;
- key and meta, `mvcc/kvstore.go:122-123`, committed at `:125`;
- auth, authUsers and authRoles, `auth/store.go:978`, with the auth revision key, committed at `:1007`;
- alarm, `v3alarm/alarms.go:113`, committed at `:121`.

The crash image below (batch timer and limit held off) has all ten buckets, the meta bucket empty: no
`consistent_index`, no `term`, no `storageVersion` key. A db holding only a prefix of the creations is reachable only by
a crash inside NewServer, before the first Save, where the WAL is unsaved and the fresh start of
`etcd-first-start-backend-ahead-of-unsaved-wal.md` removes the backend. The test also checks the restart from that
db trimmed to meta + members, and to meta alone. Those are the cases the model's boot data admits.

**How it is handled:**
- **Restart branch.** `wal.Unsaved` is false, so `haveWAL` stays true (`bootstrap.go:76-101`).
  `bootstrapWALFromSnapshot` (`:113`) logs "restarting local member" with commit index 1.
- **Consistent index 0.**
  - `UnsafeReadConsistentIndex` returns `(0, 0)` when `consistent_index` is absent, and term 0 when `term` is absent
    (`storage/schema/cindex.go:39-51`). `ConsistentIndex` reads it there (`cindex/cindex.go:112`). "restore
    consistentIndex {index: 0}" is logged.
  - `catchUpWithBackend` returns at once: 0 <= the WAL's commit (`bootstrap.go:761-763`).
  - `schema.Validate` (`bootstrap.go:345`) finds no `storageVersion` and term 0. `UnsafeDetectSchemaVersion` fails
    with "missing term information" (`schema/schema.go:103-105`), which `unsafeValidate` only logs as a warning and
    returns nil (`:36-40`).
  - In the apply, `e.GetIndex() > index` holds for every entry (`server.go:1938`, `:1948`), so every WAL entry is
    applied to the backend (`ApplyBoth`), the conf entry included.
- **Buckets re-created.** Every one goes through `batchTx.UnsafeCreateBucket`, which calls bbolt's
  `CreateBucketIfNotExists` (`storage/backend/batch_tx.go:136-137`). In the order the restart runs them (the test's
  log shows them in this order):
  1. meta: `schema.CreateMetaBucket`, `server/etcdserver/bootstrap.go:319` (`storage/schema/cindex.go:33`);
  2. members, members_removed, cluster: `Finalize` → `RaftCluster.SetBackend`, `bootstrap.go:565` →
     `server/etcdserver/api/membership/cluster.go:249` → `MustCreateBackendBuckets`,
     `storage/schema/membership.go:172-174`. This runs before `c.cl.Recover` (`bootstrap.go:567`) reads them;
  3. lease: `NewLessor` (`server.go:345`) → `initAndRecover` (`lease/lessor.go:243`) →
     `schema.UnsafeCreateLeaseBucket`, `server/lease/lessor.go:812` (`storage/schema/lease.go:28`);
  4. key (and meta again): `mvcc.New` (`server.go:367`) → `NewStore`, `server/storage/mvcc/kvstore.go:122-123`,
     before `restore` (`:129`);
  5. auth, authUsers, authRoles: `auth.NewAuthStore` (`server.go:370`) → `CreateAuthBuckets`, `auth/store.go:978`
     → `server/storage/schema/auth.go:54-56`. An absent auth revision reads as 0 and is written again
     (`auth/store.go:998-999`);
  6. alarm: `restoreAlarms` (`server.go:389`) → `NewAlarmStore` → `restore`, `api/v3alarm/alarms.go:113` →
     `server/storage/schema/alarm.go:49`.

  No other bucket exists in the crash image, and none is left absent after the restart.

`TestRestartFromIndex0BootData` (`etcd-restart-from-index0-boot-data/`, in `server/etcdserver/`). It uses the helpers
of the fork's `bootstrap_unsaved_applied_test.go` (`copyTree`, `unsavedAppliedCfg`, `observe`, `holdFirstSave`):
- a single-member first start with `BackendBatchInterval` 1 h and `BackendBatchLimit` 2^30, so only NewServer's own
  `ForceCommit`s reach the db;
- lets the first `Save` complete (synced), then holds the raft loop and copies the data directory (the crash image);
- checks the image: WAL not `Unsaved`, db at consistent index 0. It logs the db's buckets (read with bbolt);
- reboots from three images: the db as is, trimmed to meta + members, and to meta alone. Each must take the restart
  branch (raft's storage holds the WAL's HardState, term 1, and entry 1), serve 30 puts and a range over them, and
  leave every bucket of the crash image in the db, at consistent index >= 1;
- compares each reboot with the member that never crashed: the same membership, raft configuration and ConfStates.

```
$ go test ./etcdserver -run TestRestartFromIndex0BootData -count=1 -v
    bootstrap_boot_index0_restart_test.go:166: crash image db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(0) key(0) lease(0) members(0) members_removed(0) meta(0) meta keys: []
    bootstrap_boot_index0_restart_test.go:168: crash image db: consistent index 0, term 0
    bootstrap_boot_index0_restart_test.go:181: asis image db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(0) key(0) lease(0) members(0) members_removed(0) meta(0) meta keys: []
    bootstrap_boot_index0_restart_test.go:193: asis restart: WAL HardState term:1  vote:0  commit:1, last index 1
    bootstrap_boot_index0_restart_test.go:208: asis restarted db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(1) key(30) lease(0) members(1) members_removed(0) meta(5) meta keys: [confState consistentIndexRaftTerm consistent_index storageVersion term]; consistent index 34, term 2
    bootstrap_boot_index0_restart_test.go:181: meta+members image db: buckets: members(0) meta(0) meta keys: []
    bootstrap_boot_index0_restart_test.go:193: meta+members restart: WAL HardState term:1  vote:0  commit:1, last index 1
    bootstrap_boot_index0_restart_test.go:208: meta+members restarted db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(1) key(30) lease(0) members(1) members_removed(0) meta(5) meta keys: [confState consistentIndexRaftTerm consistent_index storageVersion term]; consistent index 34, term 2
    bootstrap_boot_index0_restart_test.go:181: meta image db: buckets: meta(0) meta keys: []
    bootstrap_boot_index0_restart_test.go:193: meta restart: WAL HardState term:1  vote:0  commit:1, last index 1
    bootstrap_boot_index0_restart_test.go:208: meta restarted db: buckets: alarm(0) auth(1) authRoles(0) authUsers(0) cluster(1) key(30) lease(0) members(1) members_removed(0) meta(5) meta keys: [confState consistentIndexRaftTerm consistent_index storageVersion term]; consistent index 34, term 2
    (each subtest) control:   {members:1 raftVoters:[7932960047554219430] backendCS:[7932960047554219430] snapshotIndex:33 snapshotCS:[7932960047554219430]}
    (each subtest) restarted: {members:1 raftVoters:[7932960047554219430] backendCS:[7932960047554219430] snapshotIndex:33 snapshotCS:[7932960047554219430]}
--- PASS: TestRestartFromIndex0BootData (1.00s)
```

It also passes five runs in a row (`-count=5`), together with the two sibling tests.

## Proof

No. It is the Go fact behind F12's T1 route (A) (coordinator-E's ruling, #84 7578428121). Once birth is the first
synced, non-blank `Save`, a born member's crash can leave index-0 boot data. The restart crash route must accept it:
`bkImg`/`srvCrashImageAt` gain an index-0 boot-data disjunct (generalizing (A)/(D3), which relaxed only the alarm
bucket). The restart specs (`NewServerCrash`, `bootstrapRestartBranch`) take that weaker precondition, and their
proofs follow the six creations above.

The test also bounds what the disjunct needs. In Go, a saved WAL's boot data always holds every bucket: NewServer's
`ForceCommit`s precede `Start`. So the prefix cases (meta + members, meta alone) are wider than Go reaches. They boot
too, so admitting them costs the restart proof only the creations it already performs. No `term` key and no
`consistent_index` key are needed: both read as 0.
