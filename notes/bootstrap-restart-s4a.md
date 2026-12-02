# Bootstrap restart S4-A: `recoverSnapshot`, and the canonical `bootstrapBackend` (2026-12-02, #34)

What S4-A found about the specs while proving `recoverSnapshot`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean`, proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean`). These are defects and gaps in this
repository's specs, not bugs in etcd.

## Named hypotheses (not axioms)

- `storage.snapOpensOk` (the snapshot database's open and rename succeed, and the old database's close
  succeeds) is a premise of `recoverSnapshot.spec`. It excludes `RecoverSnapshotBackend`'s error path, whose
  `Panic` would otherwise have to be proved unreachable.
- **No purge, no torn incarnation**: `walFilesR` (`RestartSnaps.lean`) is `walFilesFactsC` plus `d.cut = 0` and
  `□(walTornI dir i -∗ False)`. On a torn incarnation `ValidSnapshotEntries`'s spec returns an arbitrary list,
  so the newest snapshot record need not be the base pair. Carrying `walFilesSnapT` in the post (gap 5 as
  planned) is therefore not enough: the not-torn premise is needed at the start, too.
- `wal.ValidSnapshotEntries.specFilesR` is the form of VSE's spec that the proof takes. It is derived from the
  canonical spec (`specFilesR_of_spec`), so it adds no trust.
- `proto.CloneWalCs.spec` (`Spec/google_golang_org/protobuf/proto/CloneWalCs.lean`) is **known too strong**:
  a clone of a ConfState read from the WAL is stated as owning a ConfState with no unknown fields. That holds
  only when the record carries none. raft's `csPts` forbids unknown fields, and `RecoverSnapshotBackend`'s
  `smOpt` precondition requires `csOptA`'s `pbMsg []`, but a snapshot record written by a newer-version leader
  can carry unknown fields. Fixing this needs raft's ConfState predicates to admit unknown fields (a predicate
  decision, beyond S4-A's scope).
- `raftpb.ConfState.String.spec` is PROPOSED (a log argument only: it reads the ConfState and returns some
  string).
- `proto.SizeSnapshot.spec` (`ownSnapAt`) is the same kind of spec: `proto.Size` reads the snapshot and
  returns some number.

## Blocker for `bootstrapBackend`'s restart arm (the canonical spec)

`bootOkR` and `NewConsistentIndex`'s `P` fix `isCI cil γA.ci (srvCITriple0 cl)`, where `ciPairInv` is
`k = 0 ∨ □P k t rt`, and `srvCITriple0` needs `rt ≠ 0`. Every backend load of the consistent index during
`bootstrapBackend` runs before `SetRaftTerm`, at `rt = 0`. A load that finds the cache at `0` and reads a
nonzero index `i` needs `□ srvCITriple0 i t 0`, which is false. Those loads are:
- inside `recoverSnapshot`, when `beExist`: `SetBackend` resets the cache to `0`, and `ConsistentIndex()`
  reloads the old index, at the skip, or the snapshot's, at the recovery;
- in `bootstrapBackend`'s "restore consistentIndex" log line, after `recoverSnapshot`: in the `!beExist`
  recovery, where the cache is still `0` and the new backend holds the snapshot's index.

A load that finds the cache already nonzero needs no supply (`wp_ci_getAt`'s `st.k = 0 → …` holds), so the
log line is fine after a `beExist` restart. So no restart with a nonzero backend index can be proved under the
current contract, and assuming the supply as a named hypothesis would make the arm vacuous. This is a contract defect: either `srvCITriple0` admits `rt = 0` for indices loaded from a
backend, or the boot window has a load rule of its own. Neither is in S4-A's remit (no contract edits), so
`recoverSnapshot.spec` is generic in `CP` and takes the supply as a premise.

## Contract mismatches S5 has to settle

- `bootOkR`'s `Hthr` states the apply thread at `k = j`. In the `!beExist` recovery (case 2), Go never reloads
  `ci`, so the state is `⟨0, π0.m0.1, 0, false⟩`, `k = 0`. `recoverSnapshot`'s post gives
  `k = if beExist then π0.m0.1 else 0`. `bootOkR` should accept a `bootWinSt` state here.
- The deferred `be.Close()` on `bootstrapBackend`'s error paths does not arise in `recoverSnapshot` itself.
  It is `bootstrapBackend`'s concern.
- The restart arm also needs an existence law for `Exist` on `fileHolds p D`: with `b = false`, `D = ∅`.

## Linking

`ValidSnapshotEntries` and walpb's `GetTerm`/`GetIndex` are linked only in the WAL `Link`, not the server's,
so `recoverSnapshot` is not linked in the server `Link` yet. This is the same situation as
`openWALFromSnapshot`, which S5 links.
