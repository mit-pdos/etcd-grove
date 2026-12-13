---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver: a first start's backend commits the bootstrap conf entries before the WAL holds any Save

The question (#84 7562627096, F12; coordinator-E's condition 2 in 7578014135): on a member's first start, can the
backend durably commit index >= 1 while the WAL still holds no synced `Save`, and if a crash leaves that state, does
the next start recover correctly?

**Why not an issue:** the state is reachable, and the fork handles it: the next start bootstraps fresh. Checked at the
fork `upamanyus/etcd@94728676f` (go1.27.1, raft v3.7.0) by reading the code and with a passing test (no failing test
exists). It is our model that was wrong (theorem A's premise `hNSC`, which demanded a restart here: F12).

**How it is reached:**
- raft's `Bootstrap` commits the conf entries, and the first `Ready` carries them as `CommittedEntries`.
- The raft loop hands them to the apply thread (`applyc <- ap`, `server/etcdserver/raft.go:252`) before it saves the
  Ready (`r.storage.Save`, `:276`).
- The conf apply writes the backend's `members` bucket and the consistent index, and the backend's batch timer
  (`defaultBatchInterval`, 100 ms, `server/storage/backend/backend.go:38`) commits it, with no `ForceCommit`.
- A crash before the Save reaches the disk leaves `wal.Unsaved` true beside a backend at consistent index 1.

**How it is handled** (`server/etcdserver/bootstrap.go:76-101`): the next start finds the unsaved WAL, removes the
backend durably (`removeBackendDurably`, `:288`), discards the WAL (`wal.Discard`,
`server/storage/wal/unsaved.go:99`) and starts as a first start.

`TestUnsavedWALTickerCommittedBackend` (`etcd-first-start-backend-ahead-of-unsaved-wal/`, in
`server/etcdserver/`, beside the fork's `bootstrap_unsaved_applied_test.go`, whose helpers it uses):
- holds the raft loop's first `Save`, and waits for the apply;
- polls a copy of the data directory (the crash image: every write that reached the file system persisted) until the
  copied `db` holds consistent index >= 1, with no `ForceCommit`;
- checks that the image's WAL is `Unsaved` and that its backend holds the member;
- reboots from the image. It logs "removed the backend of a WAL that holds no saved state" and "discarded a WAL that
  holds no saved state", then "starting local member" (a first start, raft at term 0);
- compares the reboot with the member that never crashed: the same membership, raft configuration and ConfStates.

```
$ go test ./etcdserver -run TestUnsavedWALTickerCommittedBackend -count=1 -v
    bootstrap_unsaved_ticker_test.go:75: crash image: consistent index 1, 1 member(s) in the backend
    bootstrap_unsaved_ticker_test.go:98: control:   {members:1 raftVoters:[7932960047554219430] backendCS:[7932960047554219430] snapshotIndex:33 snapshotCS:[7932960047554219430]}
    bootstrap_unsaved_ticker_test.go:99: restarted: {members:1 raftVoters:[7932960047554219430] backendCS:[7932960047554219430] snapshotIndex:33 snapshotCS:[7932960047554219430]}
--- PASS: TestUnsavedWALTickerCommittedBackend (0.41s)
```

## Proof

No. It is the Go fact behind F12. The model's first start was born when the γi shot happened. The backend's keep
(`bkImage.srvKBF`) forces that shot at a commit of index >= 1, and the WAL's fresh flag flips at the first `Save`'s
write. So the crash above goes `.crashed w` with `σ.commit = 0`. There theorem A's `hNSC` (`NewServer.arm.law … (.crashed w)`)
demands a restart, which Go never does. F12 moves the birth to the first synced, non-blank `Save`.
