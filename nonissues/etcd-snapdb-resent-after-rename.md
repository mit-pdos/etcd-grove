---
upstream: none
checked: 2026-12-28
links: []
blocks-proof: no
---

# etcd: a snapshot sent twice leaves a `.snap.db` file behind after its first copy was applied

A follower saves the database of a received snapshot as `<index>.snap.db` (`Snapshotter.SaveDBFrom`, on the peer handler's
goroutine), and the apply loop renames that file onto the backend's path (`OpenSnapshotBackend`, `storage/backend.go`). If the
follower's answer and its raft acknowledgement are lost, the leader reports the send as failed and sends a snapshot again. With no
write in between it has the same index. The handler does not compare the index with the snapshots it already received, so
`SaveDBFrom` links a new file at the name that the rename freed. Raft ignores the second snapshot, and nothing opens the file.

`TestSnapshotSavedAgainAfterItsFileWasTaken` (`examples/axiomcx/snapresend`) shows it on a three-member cluster of the fork's server
(`a8f0b4b4eb9a`), with proxies that lose member 2's messages for 300 ms: 10 runs of 10. After the member's restart and 60 more writes the file was gone in all 10.

**Why not an issue:** the file costs only its disk space until the member's next disk snapshot, whose `Release` removes every `.snap.db`
file below its index (`snapshotter.go:45`). The member goes on applying entries, and it restarts normally.

## Proof

no: but the axiom on `SaveDBFrom` did not allow for it, and was false for this order of calls
(`notes/axiom-review/savedbfrom-relink.md`). Its repair keeps the claim on such a name in the snapshot directory's invariant.
