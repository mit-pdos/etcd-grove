---
upstream: none
checked: 2026-12-12
links: []
blocks-proof: no
---

# etcdserver: after a restart inside the boot window, a snapshot can record only part of the boot configuration

A new cluster's member applies its bootstrap conf entries one `AddMember` each; a backend commit
between two of them followed by a crash leaves a backend at consistent index `i`, `0 < i < bootLen`
(`etcd-restart-from-interior-boot-data.md`). The restarted member's raft tracker is the first boot
voters, and replaying the remaining boot entries through `node.ApplyConfChange` grows it one voter at
a time. If raft hands those entries to the apply thread in more than one `Ready`, the apply thread can
reach the end of a batch at `ai' < bootLen`, and `snapshotIfNeededAndCompactRaftLog` may snapshot there:
`CreateSnapshot(ai', ep.confState)` with `ep.confState` the first `ai'` boot voters, where every other
member's configuration at `ai'` is the whole boot set.

**Why not an issue:** found by reading the code, no test. Reaching it needs a batch boundary
inside the boot entries after the restart: raft caps a `Ready`'s committed entries at
`MaxCommittedSizePerReady` (defaulting to `MaxSizePerMsg`, 1 MiB in etcd: `server/etcdserver/raft.go:38`,
raft `raft.go:319-321`; and `maxApplyingEntsSize`), so the boot entries after `i` must exceed about
1 MiB: thousands of initial members. The trigger itself is cheap: `shouldSnapshotToMemory`
(`server/etcdserver/server.go:1266-1268`, every 100 applied entries; `ep.memorySnapshotIndex` starts at
the snapshot's index, `:804-808`, 0 here) or `shouldSnapshotToDisk` with any `--snapshot-count`.
Whether the snapshot can harm safety is not settled: restored on this member (WAL), the boot entries
past it are committed and unapplied, so raft's `hasUnappliedConfChanges` keeps it from campaigning; a
`MsgSnap` of it to a member whose log ends at `ai'` would leave that member with a prefix tracker and
no pending conf entry (compare `etcd-fork-catchup-partial-boot-confstate.md`, where a partial boot
ConfState lets a member elect itself).

## Proof

`blocks-proof: no` (member-start lead 18, 2026-12-12; until then `yes`). Go's snapshot inside the boot batch is a
valid boot-prefix snapshot, and the proof certifies it as one: raft's `snapshotValid` reports the conf state's
membership only at or past the boot log (codex-1's C2, `snapshotCert_make_boot`), and the apply thread's snapshot is
certified at the applied members (`SnapCert.lean`'s `srv_snap_cert_lb`, from `epCsCfg`/`epCsSnap`: not empty, among
the voters, the voters once the boot log is covered). The replay window's boot configuration and the merged snapshot
message carry the same certifiable membership (`epCsSnap`, `epReplayCfg`, `replayImageMetadata`), so no consumer
needs the voters inside the boot batch any more, and the temporary facts that excluded the case (`rnRestartOk`'s
bootK0 conjunct, `applyAll.specBatch`'s bootK0 premise) are gone. Whether a `MsgSnap` of such a snapshot is harmful
to its receiver is raft's side (`etcd-fork-catchup-partial-boot-confstate.md`); the proof's receiver installs only
snapshots past the boot log.
