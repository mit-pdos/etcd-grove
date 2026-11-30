---
upstream: none
checked: 2026-11-28
links: []
blocks-proof: yes
---

# wal (the Goose fork only): `ReadAll` fails with `ErrSliceOutOfRange` on a reachable WAL after a received snapshot's record dangles

In the fork that this repository verifies (upamanyus/etcd, every pin since `6293455e0`/`ce3dbc097` of
2026-11-02: `8c28a4296`, `lean`'s `df6af0c36`, `be2e2542f`), `ReadAll` clears the entries it has read at the
start snapshot's record when that snapshot is above the commit saved before it (a received snapshot). A
follower killed between the received snapshot's `SaveSnap` and the `Save` of its hard state restarts with
its old log and term (the record is above its commit, so not valid), accepts entries above the snapshot's
index from its old term's leader, and is later overwritten from at or below that index by a newer leader
that commits past it. The snapshot is then the restart's start, the cleared entries are followed by the old
leader's entries with a gap, and `ReadAll` returns `ErrSliceOutOfRange` (`bootstrap`'s `lg.Fatal`): the
member cannot restart. Upstream's `ReadAll` (no clear) reads the same WAL as raft's log.

**Why not an issue:** a bug in the fork's own change to `ReadAll` (`nonissues/etcd-wal-stale-entries-above-snapshot.md`,
the fix of an upstream finding), not in upstream etcd. Test: `examples/axiomcx/walreadallgap/`
(`TestReadAllGapAfterReceivedSnapshot`), real crashes through the WAL's public API; it fails at the fork pins
above and at `6293455e0`, and passes at `ab3c28d9a` (the fork just before it), upstream `f061acd09` (the fork's
upstream base) and upstream `main` `84a45138f`. Its variant `TestReadAllGapSnapshotResent` (the snapshot sent
again, no overwrite) fails at the fork the same way and upstream with the stale entries the fork's change
removed. Raft allows the run: the restarted follower's term is the old one (the higher term was in the
unsaved hard state), so the old leader's `MsgApp` is accepted; a leader whose log still holds index 10's
entry (a member that compacted less) finds the conflict at 10 by its reject hint and overwrites from there.

## Proof

yes: the restart contract's reader (`walRead`, `walReadAt`) models this `ReadAll` (`readEnt` past the end is
`none`), so a crash invariant saying every crash prefix is readable is false after the overwrite
(`notes/axiom-review/row3-reader-packet.md`, "Fork ReadAll regression"); row 3's `hrd` needs the fork fixed.

## Notes

Fix (local, not pushed: `notes/axiom-review/row3-readall-gap-fork-fix.patch`, on `be2e2542f`): after the clear,
until an entry at or below the start truncates, an entry past the end is dropped. Both tests pass with it and
so do the WAL package's read, open, repair, save, cut and snapshot tests. Found by R3-10, reproduced by R3-11.
