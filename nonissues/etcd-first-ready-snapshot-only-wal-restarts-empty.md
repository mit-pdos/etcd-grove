---
upstream: none
checked: 2026-12-13
links: []
blocks-proof: yes
---

# etcdserver: a founder that crashes after saving a received snapshot record, before its first `Save`, restarts with an empty log and no voters

A member of a new cluster (`--initial-cluster-state=new`) that receives a leader's snapshot
before its first `Ready` is persisted, and crashes between the raft loop's `SaveSnap` and its
`Save`, comes back as a node at term 0, commit 0, with no voters and an empty log: the
bootstrap entries the founder started with are gone, and so is the snapshot.

**Why not an issue:** only the receiver is reproduced. The input (a `MsgSnap` reaching a founder
before its first `Save`) is constructed by hand; no path by which an honest leader of a static
founder cluster sends it is established. The leader sends a snapshot only to a peer it marked
`RecentActive` (`raft.go:686`), clears every peer's flag on becoming leader (`raft.go:818-840`,
`:970-988`), and sets it only on a `MsgAppResp`/`MsgHeartbeatResp` (`raft.go:1425-1429`,
`:1625-1626`), which a founder sends only after its first `Save` is synced
(`etcdserver/raft.go:264-341`). And the restarted member loses nothing the cluster relies on: it
never acknowledged anything, so no committed entry depends on it; it cannot campaign (no voters)
and catches up from the leader. No panic was observed.

What the code does (fork pins of `examples/go.mod`: server `8b012706e4ed`, raft `f3888e784685`):
`etcdserver/raft.go:255-264` runs `SaveSnap` (whose WAL `SaveSnapshot` syncs its record,
`storage/wal/wal.go:1552-1592`) before `Save`. On restart `wal.Unsaved` answers `false` (the
positive snapshot record, `unsaved.go:36-95`), `ValidSnapshotEntries` keeps only the creation
record at index 0 (`wal.go:1122-1130`: no saved hard state reaches the snapshot's index), the
backend's snapshot recovery is skipped at index 0 (`storage/backend.go:113-125`), and
`bootstrap.go:135-151` takes `RestartNode` at an empty configuration. A later heartbeat persists a
term-only hard state at commit 0.

**Evidence:** zeldovich-codex-1, #92 comment 7667180217 (2026-12-13) and its notes
`/shared/tmp/zeldovich-proving-3/wal-p1-codex1/snapshot-cut.md`: a probe test,
`probe/server/etcdserver/snapcut_z_test.go`, in a copy of the pinned server and raft modules
(not self-contained, so not copied here), Go 1.27.5, five passing runs: `Ready` #1 carries the
snapshot at 50; after the cut, `Unsaved` is false, the valid records are `[0]`, the restarted
follower is at term/commit 0 with no voters; the next `Save` is term 2, commit 0. Sender side:
raft's `TestIgnoreProvidingSnap` with its forced `RecentActive = false` replaced by an assertion
that leadership already cleared it, and `TestProvideSnap`, five passing runs each.

## Proof

yes, until the producer of `P1Iface.hist` (codex-1's) is proved; under B the input is excluded on reachable
histories. Raft's Lean leader step abstracts `RecentActive` away
(`Proof/go_etcd_io/raft/v3/stepLeader/CheckQuorum.lean:17`, `Rest.lean:957`, `:1530`), so the model alone admits the
input, and the founder floor W45 P1 relied on (`WalP1Gate.P1Iface.floor`: every written prefix of a first boot's
history reads at least the bootstrap commit) was false at this cut (ledger, W45 Addenda 5-6); the image was then routed
to a restart no present law took (`savedBootR`, `rnBootWal`'s and `newRaftNode`'s restart arms, C12/W06 all assume the
boot batch: Addendum 6).

Decision B for the fixed founders (zeldovich-codex-1, #92 7672450562; ledger W45 Addendum 11): the proof excludes the
input on reachable histories instead of handling its image. Raft's side (codex-1) shows that no received-snapshot
`Ready` reaches a founder while it holds its initial durable raft state, before `SaveSnap` (a positive-term entered
reCamp key contradicting `ownDurGhost` at `RaftState.init`). The WAL side
(`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/m1/WalG2Prefix.lean`) states it as the history
predicate `walBootFirst cl.bootLen Hs` (the history's first written record is a `Save` committing the boot batch), kept
by every later write, and proves the floor from it (`walBootFirst_floor`, with `walCommitMono`). `P1Iface.floor` is
restored to its statement without the `walFresh` disjunct, and the gate's snapshot-only endpoint is gone. The
receiver behaviour described above is unchanged and still real; what the proof now rests on is the sender argument in
"Why not an issue", made a proof obligation (`P1Iface.hist`'s producer, codex-1's).

## Notes

To make it an issue one would need an honest leader's send path to a member before its first
`Save` (a reset data directory, a changing configuration, or a delayed message from an earlier
incarnation all appear to need a prior synced `Save` of this member).
