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

## H47: re-review over the new vocabulary (2026-12-06, worktree i88w-snapshot, branch `i88w-snapshot/2026-12-06`, 774721d5bc)

Reviewer: H47 (not an author; `axiom` skill, read-only, no .lean edited, nothing pushed). Files:
`Proof/.../etcdapi/server__defrag.lean` (the axiom, unchanged), `Spec/.../etcdapi/server__defrag.lean` (the
triple, textually unchanged: `isPkgInit ∗ srvMu s g sn ∗ srvSnap s ∗ levelTok 1`, `FsNoErr`; post `levelTok 1 ∗
code ∈ {cOK, cErr}`), and its vocabulary as changed on this branch (`git diff origin/lean...HEAD`): `SrvDefs.lean`
(`keyInv`, `snapRes`, `srvSnapAt`, `srvSnap`, `srvRd`, `srvShare`, `srvMuR`, `srvMu`) and `SrvInv.lean`
(`SrvNames.key`, `snapDirClaim`, `srvBoot` with the whole call permission and the whole key token). Go:
`examples/bbolt/etcdapi/server.go` (`defrag` 387-426, `defragdb` 317-366, `snapshot` 162-195, `runOp` 199-254, its
callers `oneShot`/`view`/`shared`/`serveSession`, `serve` 453-519). Go evidence: `h47_defrag_test.go` (beside this
report), run with `go test -overlay` at GOTOOLCHAIN=go1.27.3 (package untouched): 2 tests, both PASS.

**Verdict: survives (sound as restated). No counterexample program found.** What changed is only where the
directory's call permission comes from: before, `srvMuR … qc 1` held a share `qc` of it; now it lives whole in
`keyInv`, and the writer borrows it with `srvShare 1`'s half of the key token. The writer always gets it,
and returning it is an obligation the axiom's (future) proof can meet, so the restatement neither adds a
Go behaviour the axiom wrongly excludes nor makes the pre unsatisfiable. H37's verdict on the rest (§1 to §5
of the review above) still holds: the Go code of `defrag` and of the other users of `s.db` did not change on
this branch (`git log origin/lean..HEAD -- examples/bbolt/etcdapi/server.go` is empty).

### Attacks tried

1. **What the writer receives under `s.mu`'s write lock.** `RWMutex.wp_Lock_guard_of` gives `srvMuR s g sn R dir 1`
   = `srvShare s g sn c 1 ∗ osPathS R dir (own 1) sn.dir`, and `srvShare … 1` holds `ghostVar sn.key ½ false`.
   `R`, `dir` are `srvMu`'s own, and so are the `keyInv sn R dir γs` and `srvSnapAt` beside the guard. Opening
   `keyInv` with the writer's `½ false`: case (B) (`key ½ true`) disagrees with `false`, and case (C) (`key ½ ∗
   key r`) adds up to `1 + r > 1`. Both are contradictions, so the invariant is in (A) and the writer takes
   `osCallPerm (callKey R dir) 1`, leaving (B). The writer can borrow the permission whenever it holds the lock,
   whatever ghost state a caller set up. The other `srvSnapAt` copies (in `srvShare`'s existential, in `srvSnap`)
   may be at other `R`/`dir`/`γs`, but defrag needs none of them: `srvMu`'s matches its path. `srvSnap s` in the
   pre is now redundant (its `sn` is unconstrained, but nothing needs it). No gap.
2. **Returning the permission before `Unlock`.** `Unlock` needs `srvMuR … 1` back, so `key ½ false`. From (B),
   the only way back to a `false` half without losing a share is (A), which needs the whole permission. (C)
   would need a share `r` taken from the writer's own half, and then `srvMuR 1` is short. So the axiom
   implicitly claims that `defrag` returns the whole permission. That is dischargeable: the Fs specs defrag would
   use hand the permission back in their posts (`os.Remove.specDirS` takes and returns `osCallPerm … 1`; the
   path calls take `q` and return it), and Go consumes nothing. A crash while `keyInv` is in (B) does not matter:
   `keyInv` and `sn.key` are per generation, and `srvCrash.law`, now proved (`srvCrash_law_holds`), mints a
   fresh `srvBoot` with the whole permission and the whole key token. No gap.
3. **Interference with `snapshot` (`snapMu`, the name `snap`).** In Go, `snapshot` is reached only through `runOp`,
   which is always under `serve`'s `s.mu.RLock` (oneShot, view, shared's goroutines joined by `wg.Wait` before
   `rollback`, serveSession). So `defrag`'s `Lock` excludes every snapshot, and `defrag` never names `snap`. In the
   logic the same exclusion holds by construction. A snapshot's `srvRd s sn r` is a share of `sn.key` that only a
   reader's `srvShare` can lend, so while a snapshot holds the borrowed permission (state C) the readers' half is
   incomplete and `Lock` cannot return `srvMuR 1`. Even a hypothetical program calling `s.snapshot(tx)` outside the
   lock would need `srvRd`, so it is not an attack, and in Go `snapshot` only reads `tx` (bbolt's `Close` waits for
   open read transactions through `mmaplock`, so it blocks rather than panics). `TestH47SnapRace`: one goroutine
   runs 150 defrags (limit 0..2) while 5 goroutines run `view`/`shared` with `opSnapshot` (two concurrent snapshots
   per `shared`, serialized by `snapMu`) and `opHash` under `RLock`. `db.tmp` starts as an empty directory. No
   panic, every defrag returns codeOK, every snapshot dump is whole (2 buckets).
4. **Data unchanged, a zero-length value.** `Op.Val` is documented as never empty, but if `Found` of a zero-length
   value changed across the copy, the invariant's `stEnd evs` would be a lie. `TestH47EmptyValue`: `Put(k, "")`,
   then defrag(0), and `Get` reports `Found:true` both before and after. No gap.
5. **`defragdb`'s own panics** (333 a root name that is not a bucket, 337 `CreateBucketIfNotExists`, 356 `Put`).
   The first start has no `db` (`Start.lean`, `srvGen0_alloc`: nothing under `dir`), so every datum came through
   the server's own bbolt calls. Those create only top-level buckets with names bbolt accepted and pairs bbolt
   accepted (non-empty keys within `MaxKeySize`, values within `MaxValueSize`), and `tmpdb` is fresh, so none of
   the three branches is reachable in Go. That they are reachable *in the model* only if a request outside
   `opFits` got through is R5 (H37), an obligation and not a soundness hole.
6. **Crash in the middle.** Nothing in this restatement touches the phases (`live`/`lent`/`closed`/`opening`) or
   `srvXcl`. The crash law the axiom's phases lean on is now proved instead of assumed, which strengthens H37's
   §5. H37's analysis of the ext4 behaviour (the old file fdatasync'd at each commit, `tmpdb.Sync` before the
   rename, either inode at `db` after a crash between rename and `syncDir`) stands. Not crash-injected.

### Caveats (provability, not soundness)

- **R7 (new): `db.tmp` as a directory.** The only reason defrag needs the *whole* call permission is
  `os.Remove(tmpPath)` on a directory (`os.Remove.specDirS`). That spec also needs the whole claim on the
  directory's own names (`osNames J (.except [])`). This branch added the analogue for `snap`
  (`snapDirClaim`), but `srvBoot`/`srvXcl`'s claim on `db.tmp` (`ht`, any) carries none. In Go `db.tmp` is
  never a directory (the start condition has nothing under `dir`, and only defrag creates `db.tmp`, as a file),
  but W5 will need either a `snapDirClaim`-like conjunct for `db.tmp` or a fact excluding a directory there
  (in `srvBoot`, kept by `srvCrash.law`). Without one, the whole permission buys nothing for that case.
- **Stale prose.** The spec header still says `srvMuR … 1` holds "the directory's path and call permission at
  `R`", and that `srvSnap` is in the pre "for `s.dir`'s points-to and `osInv`". Both now come from `srvMu`
  (`keyInv`, `srvSnapAt`), and `srvSnap` is redundant. The axiom's docstring ("the directory's share … in
  `srvMu`") is likewise dated. Doc-only.
- R2 to R6 from H37 are unchanged.

### Not tried
A Lean counterexample (no Go panic to prove). The `-race` detector. Real crash injection.

### Proposed README row update (`notes/axiom-review/README.md`, verdict column)
**survives** (2026-12-06, H37; re-reviewed 2026-12-06 by non-author H47 at `i88w-snapshot` 774721d5bc over `keyInv`/`srvSnapAt`: the writer's `srvShare 1` key half forces `keyInv` into its free state, so defrag always borrows the whole call permission and can return it; snapshots are excluded by `s.mu` in Go and by the key token in the logic; 2 more Go tests pass; new provability caveat R7: no directory claim on `db.tmp`)

## H64: re-review over W5's vocabulary (2026-12-06, branch `i88w-w5b/2026-12-06`, coordinator-E #88 7467189490's condition)

Writer: H64, the implementer of the change (not the author of its texts, H62; **not** a non-author review: a
fresh non-author read may still be wanted). The axiom's text is unchanged; its meaning moves because its pre's
`srvMu` holds `srvGenCtx`'s `srvCtx` and `logCtx`, whose definitions changed. `nomention` over all roots
(`TCB_CACHE=`, the changed names `SrvCell`, `srvPhase`, `srvRec`, `LogWf`, `askedCommit`, `dataFits`,
`txnKeepsFits`, and the new `renDbH`, five `.law`s, `defragdb.spec`, `syncDir.spec`): **only this axiom** mentions
any of them (7 of the names; no other axiom). Each change, by polarity (an invariant is both what the axiom may
assume of the shared state and what it must leave):

1. **`lent c evs`, the phase `⌜evs = evs0⌝ ∗ srvRec …`** (stronger, a phase only defrag enters and leaves): the
   axiom now also claims the log does not move while the cell is lent. True of Go: `defrag` holds `s.mu`'s write
   lock from the lend to the reopen, and every event (read, commit) is appended by a reader under `s.mu.RLock`
   (H37 §2); in the logic every appending law needs `srvCell q (.live c)`. Dischargeable: `srvLend`/`srvUnlend`
   are now proved (`SrvLaws.lean`), and `srvCrash.law` (proved) covers the new `lent` arm.
2. **`closed evs h` holds `fileHoldsMDurCI`** (weaker: `fileHoldsMDurC ∨ (D = ∅ ∗ fileInitC)`): the axiom must
   leave less in the closed phase; the only other reader of it is `srvCrash.law`, proved over `CI` (its closed
   arm no longer converts). Claims less; no reader is weakened that is not proved.
3. **`LogWf.fits`** (stronger log invariant: every state of the log within bbolt's limits): the axiom may assume
   it and must keep it; defrag appends no event (it only raises `δ`, through the proved `srvReopenAU`, which uses
   `LogWf.raise`, keeping `fits`). True of Go: every committed state came from `opOk` operations (H47 §5), now
   proved (`txnKeepsFits_of_opOk`, the commit law over `askedCommit`'s `⌜txnKeepsFits t⌝`) instead of argued.
   It is what `defragdb`'s three panics need (`srvLend` returns `dataFits (stEnd evs)`).
4. **`askedCommit`'s `⌜txnKeepsFits t⌝`** (inside `logInv`'s `evOk`): minted only by `tok_askCommit` (proved, from
   `opOk`); defrag neither mints nor consumes one. Neutral for the axiom.

**Verdict: still true of the real Go `defrag`** (no new Go behaviour excluded, no pre made unsatisfiable): each
step `defrag` takes now has a proved law (lend; copy over `dataFits`; unlend on a failure before `db.Close()`;
close; rename of `db.tmp` over `db`; `syncDir`, proved; reopen with `δ := n`), so the axiom is closer to its proof,
which still needs `defragdb.spec` (stated, unproved: R6) and the durable non-crash `Close` (R4, `fileHoldsMDurC`).

## H66: non-author re-review over W5's vocabulary (2026-12-06, branch `i88w-w5b/2026-12-06` @ 673d03032e)

Writer: H66, a fresh reader (not the author of the texts nor of the change; read H64's note only after forming
its view). **Verdict: survives**: no execution of the real Go code violates what the axiom now claims.

1. **`lent c evs` pins the log.** `defrag` holds `s.mu`'s write lock from `s.mu.Lock()` (`server.go:388`, released
   by `defer`) over the whole window, `os.Remove(db.tmp)` (392) to `s.db = db` (424), codeErr returns and panics
   included. Every path reaching `Begin`/`View`/`Commit` on `s.db` runs under serve's `RLock` (470, `defer`):
   `oneShot`, `view`, `shared` (its goroutines joined by `wg.Wait()` before the rollback), the session
   (`serveSession`'s `end` and every `rollback` before the deferred `RUnlock`); the decode-error returns append
   nothing; `snapshot` opens `dir/snap`, another database; `reqDefrag` is dispatched before the `RLock`; `Server`
   opens `db` before any `serve`. In the logic every appending law (read, reset, commit) and the raise need
   `live`; the only other moves of the log are defrag's reopen and the crash law. So the copy is the whole log's
   state, durable (`Sync`, rename, `syncDir`) before the reopen's `δ := n`.
2. **`closed` over `fileHoldsMDurCI`**: weaker; its producers give `fileHoldsMDurC`, its consumers (the reopen's
   `openFileC`, the proved crash law) need no more. No Go behaviour involved.
3. **`LogWf.fits`**: a state changes only by a commit, which needs `askedCommit` and so `txnKeepsFits`, minted
   from the checker's `opOk` operations; the empty start and crash truncation keep it. Defrag appends nothing.
   Of `defragdb`'s three panics, `fits` excludes the `Put` (356) and `CreateBucketIfNotExists` (337) ones; the
   third (333, a root name that is not a bucket) is excluded by the root holding only buckets, not by `dataFits`
   (a refinement of H64's point 3).
4. **`askedCommit`'s `⌜txnKeepsFits t⌝`**: neutral for defrag; its two minters (`oneShot`, session) are proved.

Agrees with H64's note on all four points; re-checked H64's "H37 §2" claim path by path. Open in the proof, not
falsities: R4 (durable non-crash `Close` of the NoSync copy) and R6 (borrowed slices across the copy's commits).

## Closed: the axiom is retired by a proof (W5, H74, 2026-12-07)

`server.defrag.wp_proof` is now a theorem (`Proof/github_com/mit_pdos/etcd_grove/examples/bbolt/etcdapi/server__defrag.lean`,
H68's draft finished by H74), over its callees' specs and the server's laws, linked as `etcdapi_server__defrag`; the spec
(`server.defrag.spec`) is unchanged. R4 came from bbolt R4-A (`DB.Sync.spec`, `DB.Close.spec` at `caller true` giving
`fileHoldsMDurC`), with `tmpdb`'s writer right threaded through `defragdb` (its spec gained `boltWr γt 1 false` in and out,
ledger 2026-12-07, coordinator-E #88 7473772959); R6 is `defragdb.wp_proof` (H67) over R6's `Bucket.Put.spec`/`putLoan`;
R1-R3, R5, R7 as the proof's header says. Commit: see `git log` of that file (branch `i88w-w5c/2026-12-07`).
