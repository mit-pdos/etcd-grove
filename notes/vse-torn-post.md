# `wal.ValidSnapshotEntries.spec`'s torn disjunct (S6 (W))

## Handoff (2026-12-03, branch `s6-wal/2026-12-03`, off `s5-bootstrap/2026-12-02`)

**Stopped before any Lean change: the requested post is false in the model** (and in Go, given a
torn `Type` byte). Nothing in the trusted text (`W1`, `W1Bytes`, `AsOfW`, `premise_w1_one_moment.go`)
needs changing for this finding, and changing it would not help (below). The statement needs a
redesign by the coordinator and the WAL owner before any proof.

## The requested change

```
before:  WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L
after:   WalFs.walTornI dir ic ∗ ∃ c : w64,
           ⌜uint.nat (walLastHS (d.H.map WalOpG.toM)).Commit' ≤ uint.nat c⌝ ∗
           walSnapsAt ps (walValidSnapsAt (d.H.map WalOpG.toM) d.cut c)
```

It rests on "past the synced history the bytes are only the torn `Save`'s frames". That premise is
false: past the synced point there can be the frames of **several** operations, the last one's
records among them.

## Counterexample

- `Save` syncs only when `raft.MustSync` (S/wal.go `Save`: `if mustSync { return w.sync() }`;
  `WAL__Save.lean`'s `walMustSync`). A commit-only `Save` (no entries, same term and vote: a follower
  learning a new commit) writes its state record and returns **unsynced**.
- `SaveSnapshot` (S/wal.go:1148-1173) writes its snapshot record, then syncs. `RecordSnapshotDrop` the
  same with its drop record.
- Run: synced history `S` with last commit 10, so `d.m = |S|`. Then `save1` = `Save(hs{commit 12}, [])`,
  unsynced. Then etcd's snapshot at `applied = 10` (`storage.SaveSnap`: the `.snap` file first, then WAL
  `SaveSnapshot({Index 10, Term t})`). The crash comes after the snapshot record's write, before its
  `fdatasync`.
- A crash allowed by the semantics and W1:
  - `save1`'s state frame keeps its length word, CRC and `Data`. Its byte 9 comes back as the zero under
    it (preallocated, or `ZeroToEnd`), which W1 exempts (`W1Bytes`).
  - The snapshot frame comes back whole, as of its own write (`AsOfW`).
- The crash's image is `I = S` (`walImgS`: a prefix of the history at least `d.m` long). `save1`'s
  frame is not `S ++ [save1]`'s stream, because byte 9 differs. `CrashTo` holds with `PendStopW`: no
  pending run, then the torn head (`StopAt`, `HeadAt`), then `RestEnc` (the snapshot record is
  `RecEnc`), then `Typ89` (byte 9 is 0, then 5, then zeros).
- On this incarnation (`walTornI`), `validSnapshotEntries` reads `S`'s records, then the type-0 record
  (no `default` arm), then the snapshot record `(10, t)`. The last state record is `S`'s (commit 10), so
  `(10, t)` passes the filter.
- `(10, t)` is a snapshot record of the pre-crash history but not of `d.H = S`. So no `c` makes the
  list `walValidSnapsAt S cut c`.
- With `RecordSnapshotDrop` in place of `SaveSnapshot`, the list can also *lose* pairs of
  `walValidSnaps S cut`: the drop record removes the collected snapshots above its commit.

The same crash also breaks the S side's intended use (`newest_of_validAt`, T6). The newest pair can be
`(10, t)` when `S`'s newest valid snapshot is below 10. That pair is not a record of `Hs`, so
`walDanglingValid … Hs` says nothing of it. The real system is fine (the `.snap` file was saved,
synced, before `SaveSnapshot`), but no statement over the post-crash history alone can say so.

## Why trusted text would not help

Sharpening W1's bytes 8-9 to "old or new" does not exclude this crash: the old byte is 0. Excluding
it would need W1 to claim that a later frame is never durable while an earlier frame's `Type` byte is
not. Real disks do not promise that ordering without a sync, so that claim would be false. Not
proposed.

## What a correct statement needs (for the coordinator)

The torn post can only be stated over the **pre-crash** history `H0` (`I ⊑ H0`, the records read
past the head being some of `H0.drop |I|`'s records, each with its own type or 0). For example:

- `walTornI` (or a new persistent fact at the same key) records `H0`.
- The torn disjunct becomes: the pairs are `vseOut` of `I`'s records followed by records of
  `H0.drop |I|`, in order, each kept, dropped or torn to type 0.
- The WAL's crash invariant (`CrashTo`/`PendStopW`'s `RestEnc`) then has to carry "each record past the
  head is a record of the unsynced suffix's operations, in order". That changes `RestEnc`,
  `restEnc_transferB`, `pendStopW_transferB`, the crash transition and `Inv`. The S side then needs
  dangling validity over `H0`'s unsynced snapshot records too (the `.snap.db` at 10 exists: the
  snapshotter syncs it before `SaveSnapshot`).

A smaller, provable strengthening that may already be enough for some of the S side's needs:
- every pair returned is `(0, 0)` (nothing purged), or a pair of a `.snap` record of the pre-crash
  history;
- the filter's commit is at least `walLastHS I`'s.

This is still over `H0`.

## Proof plan (if a corrected statement is approved)

1. `walValidSnapsAt` and `walValidSnaps_eq_at` (by `rfl`) in `WalDisk.lean`. Still useful.
2. Strengthen `RestEnc` to an `H0`-indexed form. Re-prove `pend_restEnc_typ89`, `restEnc_transferB`
   and `pendStopW_transferB` (`TailCrashRep.lean`), and `RepairDecode.lean:517`.
3. `validSnapshotEntriesPinned`'s torn branch: split the records at the head (`walDecodeFrom_pend`),
   then a `vseOut` lemma over the history's records followed by such a rest.
4. Update the callers (`RestartSnaps.lean`'s `specFiles`, the server's `recoverSnapshot` users).
