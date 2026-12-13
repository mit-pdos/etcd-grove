---
upstream: none
checked: 2026-12-12
links: []
blocks-proof: yes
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

**Why not an issue (yet):** found by reading the code, no test. Reaching it needs a batch boundary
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

`blocks-proof: yes` for the restart inside the boot window (member-start step D, #92): the snapshot
path certifies the snapshot at the cluster's configuration (`snapshotCert_make` takes `confAt` at the
index, `SnapCert.lean`'s `srv_snap_make`), which the partial ConfState is not. Until the raft model
says how such a snapshot is certified (or that it cannot be made), the apply thread's snapshot
consumers need the voters, which the applied members are only past the boot log
(`srvMemIds_cfg_inv`). Question posted to codex-1 on #92 (member-start lead 15, 2026-12-12).
