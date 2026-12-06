# H37: review of the interim axiom `server.defrag.wp_proof` (worktree i88w-defrag-review, 0f2e5b9d05)

Reviewer: H37 (not an author; `axiom` skill, read-only). Files: `Spec/.../etcdapi/server__defrag.lean`,
`Proof/.../etcdapi/server__defrag.lean`, `SrvDefs.lean`, `SrvInv.lean`, `Proto.lean`;
Go `examples/bbolt/etcdapi/server.go`, `check.go`, `model.go`.
Go evidence: `notes/axiom-review/etcdapi-defrag/h37_defrag_test.go`, run through
`go test -overlay` (an overlay placing the file at `examples/bbolt/etcdapi/h37_defrag_test.go`, so the package is untouched) with GOTOOLCHAIN=go1.27.3: 3 tests, all PASS.

**Overall verdict: SOUND as stated (survives). No counterexample program found.** The post gives the
caller only `levelTok 1` back and `code ∈ {cOK, cErr}`. Everything else the axiom claims is carried by
the invariant (`srvCtx` back in `live c'` with `stEnd evs`), and the Go code supports that claim. Every
panic in `defrag` comes after `s.db.Close()` and is an environment failure that `FsNoErr` excludes.
The open items are about whether the axiom can be proved and its premises discharged (R2 to R6). None
of them is a soundness hole.

## 1. Entry state: holds
- `serve` calls `s.defrag(limit)` in the `reqDefrag` arm (server.go:460-469), before `s.mu.RLock()`
  (server.go:470). `defrag` takes `s.mu.Lock()` itself, with `defer s.mu.Unlock()`
  (server.go:388-389). No goroutine holds `s.mu` on entry.
- `RWMutex.wp_Lock_guard_of` (Perennial `Proof/sync/RWMutexGuard.lean:431-436`) needs only
  `isRWMutexGuard` (persistent) and gives `ownRWMutexWLocked ∗ ▷ P 1`. It takes no reader token, so
  `srvMu` (persistent: guard, `sDir ↦□`, `osSharedInv`, `PathFits`) is enough. `levelTok 1` is lent
  and returned, which is not double use. `srvSnap`'s `dir` agrees with `srvMu`'s through `↦□`.
- `srvMuR` at q=1 gives the whole `sDb s ↦`, `isBolt`, `srvCell ½ (live c)`, `osPathS (own 1)` and
  `osCallPerm qc`. The other half of the cell is in `srvInv`, and `srvXcl` sits in the `live` phase,
  so nothing is double-counted. `osPathS (own 1)` alongside `snapRes`'s `osPathS dq` looked
  over-committed at first, but `srvCrash.law` takes `(dir, sn.dir) ∈ R` (SrvInv.lean:483). The
  directory is therefore a root with `cs = []`, `osSpine` is pure, and the fractions are free.

## 2. "No state change" carried by ownership: holds
- Who touches `s.db`: every reader is under `s.mu.RLock` for the whole of its use. `oneShot`/`view`
  are under the deferred RUnlock of `serve`. `shared` waits for its goroutines (`wg.Wait`) before its
  rollback (server.go:303-304). `serveSession` runs inside `serve`'s RLock until the session ends
  (server.go:471, 510). `snapshot` runs inside a reader (under `s.mu` read) and uses only `dir/snap`
  and its own `sdb`. `Server` never touches `s.db` after creating `s`. So no reader can observe the
  closed `db` or the renamed file. In the logic, the writer holds `srvCell ½` and the invariant holds
  the other `½`, so no reader share (`q/2` at `live c`) can coexist with the `lent`/`closed` phases.
- The data: `defragdb` copies every top-level bucket and every pair (server.go:330-363), including
  empty buckets (`CreateBucketIfNotExists`). bbolt's `Data` is `GMap GoString (GMap GoString GoString)`
  (`Spec/go_etcd_io/bbolt/Data.lean:29-33`): no sequence numbers and no nested buckets. The server
  creates top-level buckets only (runOp, server.go:208-224), so `tmpb.Put` never hits a nested bucket.
  The copy holds `stEnd evs` exactly. The log is not appended to, and δ may be raised to n
  (`LogWf.raise`), since the copy is durable.
- `TestH37Concurrent`: 1 goroutine runs 200 defrags (limit 0..4) while 7 goroutines run `view` and
  `shared` (hash and snapshot) under RLock. No panic, every defrag returns codeOK, and the hashes keep
  their size.

## 3. R1's closure by srvXcl: holds
- In Go, `db.tmp` is named only by `defrag` (server.go:390). `db` is named by `Server`'s `Open` (before
  `s` exists) and by `defrag`. `snapshot` names only `snap`. No other thread can remove or rename
  `db.tmp` or close `db` while `defrag` runs: every other thread holding `s.db` is a reader, which the
  write lock excludes.
- In the logic, `srvXcl` (SrvInv.lean:295-297) contains `osNames … tmpName (own 1)`, the server's
  `½` of `dbName` and `boltCloser`. It sits only in the `live` phase (SrvInv.lean:307-308), and taking
  it out needs the whole cell (lock `½` + invariant `½`). The only source of the `db.tmp` claim is
  `srvBoot` (SrvInv.lean:339-345), re-minted per generation by `srvCrash.law`. The deposit step from
  `opening` to `live` is "not stated yet" (an obligation of W3/W5, not a gap in this axiom).

## 4. `ansFor (.defrag _) _ = True`: holds
- The checker (check.go:266-282) records `Txn{How: howDefrag}`: Known with no operations if the answer
  is codeOK, unknown (`never`) otherwise. `model.go:67-73`: the model ignores `How`, so a known
  read-only transaction with no operation is a no-op that can be linearized anywhere in its window.
  `WitnessLaw.lean` (`witDs`, lines 18, 390-417, 472) inserts each known defragmentation at its call,
  with no result and no state change. The answer carries one byte and no data, so nothing observable
  hides behind `True`. The checker would catch a defrag that lost data (`broken_test.go` mode
  "defrag") through later reads, and the axiom excludes that through the invariant (`stEnd evs` in
  the new `live c'`), as §2 shows the Go code honours.

## 5. Other checks
- **Error paths before Close**: holds. A failed `Remove` is ignored. `Open(tmp)` failure leads to Remove and
  codeErr. In `defragdb` every failure leaves no writable transaction of `tmpdb` open (a failed
  `Commit` rolls back in bbolt; a failed `Begin` opens none), and the deferred `rollback(tx)` of odb's
  read transaction runs on an open transaction, so it cannot panic. A failure then leads to
  `tmpdb.Close`, Remove and codeErr, with `s.db` untouched. `TestH37TmpDir`: `db.tmp` a non-empty
  directory, so Remove fails and Open fails with EISDIR: codeErr, no panic.
- **After Close** (server.go:405-423): each panic needs an fsync, close, rename, open or flock
  failure, or a mmap ENOMEM. `FsNoErr` (`GooseLang/Ext/Fs/FsNoErr.lean:22`: `NoIoErr` and
  `NoMapLockErr` on every file and every path) excludes all of these. Two other routes could fail the
  rename: `db` turned into a directory, or `db.tmp` gone. The full claims on both names exclude them,
  and so does Go, where no other code names them. `FsNoErr` does not cover a path that does not fit
  (`ENAMETOOLONG`); see R2.
- **R2 (`PathFits (dir/db.tmp)` in `srvMu`)**: confirmed and refined. In Go the premise is not needed
  for no-panic. `bolt.Open(tmpPath)` (server.go:395) comes before every panic, and if `dir/db.tmp` does
  not fit it fails, giving codeErr. If it fits, so do `dir/db` and `dir`, its prefixes.
  `TestH37LongPath`: `len(dir/db)=4094`, `len(dir/db.tmp)=4098`, and `defrag` returns codeErr with the
  data intact. In the model, however, `Open`'s success gives no `PathFits`, so W5 needs the premise or a
  `PathFits`-on-success fact from `Open.spec`. Since `Server.spec` has no such premise and `WellFormed`
  checks only the address (etcdapi.go:65-67), the premise cannot be discharged at `Server` as stated.
  This is the known question with the user. A premise only weakens the axiom, so it is no soundness
  issue. Alternative: `Server` checks `PathFits` (a length check in Go), or `Open.spec`'s success gives
  `PathFits`.
- **Crash in the middle**: holds as far as the axiom goes. The phases are `live` (copy; `db.tmp`
  possibly partial: `srvBoot` takes any `ht`), `lent` (during `DB.Close`), `closed` (Close..reopen;
  `db` names one of `I`, both durable D_n), and `opening` (reopen). `srvCrash.law` is quantified over
  `srvCtx` in any phase, and these phases' coverage is that law's obligation (R3, R4). On real ext4
  the claim behind `closed` holds: the old file was fdatasync'd at each commit (etcdOptions has no
  NoSync), and the copy was synced before the rename. One case to keep in mind for R3: a crash right
  after the rename may leave `db` naming the old inode and `db.tmp` the new one. The next generation's
  `srvBoot` claim on `db.tmp` ("any") covers it.
- **FsNoErr's scope**: it is global (every inode and path), a premise of `serve`/`Server` as well,
  which the top level discharges from `etcdapiFsSem`. It does not reach `ENAMETOOLONG` (above), nor
  `EFBIG` at `maxBytes` (`NoFileMax`). A defrag copy within the original's size cannot hit `EFBIG`
  where the original did not, modulo FillPercent 0.9 vs the original's layout. That is R5's
  neighbourhood and does not affect no-panic, since a `Commit` failure in `defragdb` gives codeErr.

## Not tried
A Lean counterexample proof (no Go panic was found to prove). The `-race` detector. An actual crash
injection (the crash claims are argued, not tested).
