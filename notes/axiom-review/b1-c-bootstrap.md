# Review (c): the four `bootstrap.wp_proof*` axioms under d6 §13 (B1 + (W-real) + B2 + B3), in-depth

Reviewer: non-author, 2026-12-05, branch `b1rev-c/2026-12-05` off `origin/imgrow3/2026-12-05` (`6df362412f`).
Method: the `axiom` skill (the claims, the Go at the pin, an attempted counterexample). Go: etcd fork
`upamanyus/etcd` at the pin `d60ae0595` (`etc/goose.py`), checked out at `$CLAUDE_JOB_DIR/tmp/b1rev-c/etcd`.
No Lean was built and no Lean file changed.

Axioms reviewed:
- `bootstrap.wp_proofOne` (`Proof/.../etcdserver/bootstrapOne.lean:80`, statement `Spec/.../bootstrapOne.lean`),
- `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean:91`),
- `bootstrap.wp_proof_dist` (`bootstrapDist.lean:116`),
- `bootstrap.wp_proofRestart` (`bootstrapRestart.lean:94`; body `bootstrapRestartContract`, `InvRestart.lean:1041`).

The first three end in `bootOk … b` (`InvBoot.lean:307`) at its default row `Rw := TRow.triv`. The restart axiom is
`isPkgInit ⊢ bootstrapRestartContract …`, two persistent `∀`s of triples whose posts are `bootOkR` (`InvRestart.lean:708`),
also at `Rw := TRow.triv`.

## Verdict

**No counterexample.** For each of the four, what §13 actually specifies is still true of Go. But **§13.5-13.7's claim that
B2/B3 make these posts "claim more" has no text behind it**, and the text it would need cannot be written with §13.6's
definitions. That is the headline:

1. **At the defaults §13 states, B2/B3 change none of the four.** `consInv` gets `Lk : TLink GF := TLink.triv`, and
   §13.6 says `metaTMR … (fun _ => iprop(True))` "where no row is kept". `bootOk`/`bootOkR` take neither a link nor a row.
   So `#Hcons` is `inv applyN (consInv γA Rw TLink.triv)`, and `Hnew`/`HmetaSnap`'s `metaTMR … (fun _ => True)` adds
   `∗ □ True`. Both are equivalent to today's text.
2. **But then the server can never use B2 or B3.** `consInv` is allocated inside these axioms (`bootstrapBackend`'s
   `consInv_alloc`, under `bootstrap`). The batch lock's `Pk` (`batchLockInv γA (metaTMR …)` in `Hnew`) is also fixed
   inside them, when `backend.New` makes the lock. An invariant's content cannot change after it is allocated. So
   `kbIcLaw_srvICF` (§13.6) would find a trivial link in `consInv` and a trivial row in `metaTMR`. This is the blocker
   T10 step 3 hit for `Rw` (`notes/etcd-dist-d6.md`, "T10 step 3, session 2", the paragraph starting
   "*Step 3, STOP*"), and it is still open: `srvImgRowM`/`srvImgRowT` are used nowhere, and all four axioms are at
   `TRow.triv`.
3. **§13.6's server row cannot be put into a boot post as written.**
   - `srvImgIr`/`srvRowBody` take `kv`, `γm`, `γs`, `γr` as fixed parameters. `kv` and `γm` are made by `mvcc.New`
     (its post, `Spec/.../storage/mvcc/New.lean:95-97`: `∃ … (γ : mvcc.WsNames)` with the store `s`), and `NewServer`
     calls it after `bootstrap` (`server.go:367`).
   - `ixLink`'s eighth of `γs.st` and `srvRLogLb γr.raft A` name the KV mirror's names and the raft names. Neither
     exists at `bootstrap`, which takes only `γ : SrvRaft`.
   - `srvShare γm bk Pk γl` takes `Pk`, the batch lock's resource. That `Pk` is
     `batchLockInv γA (metaTMR … (srvImgIr … Pk …))`, so `Pk` is defined in terms of itself. It needs a guarded
     fixpoint (`inv` is contractive) or a different `srvShare`, for example `∃ P', mvccBackend γm ½ … P'` with what the
     law needs of `P'`.
4. **So B2/B3 reach these four axioms only through a restatement of `bootOk`, `bootOkR` and `HmetaSnap` that §13 does
   not give.** That restatement needs its own review. What it can say and still be true of Go is under "What a
   restatement may claim" below: ghost allocations, plus a pass-through of the restart contract's image premise. The
   Go check found nothing that contradicts it.

Per axiom (details below):

| axiom | B1 + (W-real) | B2 (link) | B3 (row, `kvBk`) | still true of Go |
|---|---|---|---|---|
| `wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist` | post: claims more (wand left sides); the positive occurrence has no effect (plain tag) | unchanged at `TLink.triv`; no text otherwise | unchanged at `Ir := True`; `kvBk` not reached | yes |
| `wp_proofRestart` | the same, one level deeper (inside the contract's triples' posts) | the same | the same | yes |

## 1. Where each changed piece sits

The common shape, first start: `{{ pre }} bootstrap cfg {{ b err. err ≠ nil ∨ err = nil ∗ bootOk … b }}`, inside a
Lean `∀` over `cfg, U, γ, N` and pure premises. The restart shape: `isPkgInit ⊢ (□ ∀ σ Hs i L D …, ⌜…⌝ -∗ image -∗ pair
-∗ {{ pre }} bootstrap {{ … bootOkR … }}) ∗ (□ ∀ …, recovery)`. In both, `bootOkR`/`bootOk` sits in a post, so it is
positive with respect to the axiom.

Inside `bootOk` (and identically `bootOkR`):

| piece | occurrence in the post | depth / binder | polarity in the axiom |
|---|---|---|---|
| `kbIcLaw` (B1), `obsInW` ((W-real)) via `isBackend` | `"Hnew" ∷ newPostK … (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P)) …` (restart: `bootNewPool`) | top level of the post's `∃`, `isBackend`'s `∃ md, cmtInvM … md ∗ bModeTag γ md.tagOf` | positive, but **no effect**: `newPostK = newPostKM … none` holds `isStopChansM … none`, which holds `bModeTag γ none` (`InvStop.lean:127`). `bModeTag` is two discarded `dghostVar`s, so `md.tagOf = none`, so `md = plain`, whose `cmtInvM` is `cmtInv`, which does not mention `kbIcLaw`. `bootNewPool` holds `isStopChans` (the `none` tag) likewise. |
| the same, via `clusterApplyRest` | `"#Hisc" ∷ clusterApplyRest bc.cl'` (`SnapRO.lean:287`) | `□ ∀ M d W Pk f RO RW, isBackend d.γB d.P W Pk d.be -∗ … -∗ apply.isClusterRest c (fun _ => Pk) f …` | wand left side under `□ ∀`: **negative**. B1 weakens `isBackend` in crash mode (old law ⊢ new law, §13.4), so the post promises the cluster's rows for more backends: **the post claims more** |
| the same, via `HmetaSnap` | `"#HmetaSnap" ∷ □ ∀ π γB P D, ⌜…⌝ -∗ … -∗ ∀ W b, isBackend γB P W (batchLockInv (γA.withPh π) (metaTMR γ.cl π γB P)) b -∗ metaSlot … -∗ applyMetaAt …` | wand left side under `□ ∀` | **negative**: claims more, as above |
| `consInv` + `Lk` (B2) | `"#Hcons" ∷ inv applyN (consInv γA Rw)` | inside `inv` (mix); `Rw`, `Lk` at their defaults | unchanged at `TLink.triv` (point 1) |
| `metaTMR` + `Ir` (B3) | `Hnew`'s `Pk` (top level) and `HmetaSnap`'s `Pk` (wand left) | inside `batchLockInv`, itself inside `isBackend`'s lock invariant, `cmtInv` and `hooksSpec` (mix) | unchanged at `Ir := fun _ => True` (point 1); otherwise unspecified |
| `kvBk` (B3) | not in any of the four (§13.7's scan agrees) | — | — |
| `Txn.End.contract`, `certK`, the commit specs ((O5), (W-real)) | not in any of the four | — | — |

The pres: no changed name occurs in any of the four preconditions or pure premises. That covers `wal.bootRes`,
`srvTermPos`, `bootCfgRO`, the dist pre's round-tripper contract, and the restart's `srvFilesRTA`, image premise
`mvccImage …` and pair premise `srvCIPair`. The restart's image premise (`∃ γk A u, … mvccImage D (kvModel γk A) …`) is
a wand left side, and B1/B2/B3 change nothing in it.

## 2. Direction

- **B1 + (W-real), positive occurrence (`Hnew`):** weaker on paper, no effect in fact (plain tag).
- **B1 + (W-real), negative occurrences (`Hisc`, `HmetaSnap`):** the post claims more. `isClusterRest`'s rows
  (`SetVersion`, `UpdateAttributes`, `SetDowngradeInfo`) and the meta reads `applyMetaAt` are promised for every backend,
  now including crash-mode backends whose law is the new update form and which have no `obsInW` disjunct.
- **B2/B3:** no change at the stated defaults. If restated with the server's link/row, the post claims more (new
  invariant contents and ghost parts); that text does not exist yet (point 4).

## 3. Still true of Go?

### B1's extra claims (`Hisc`, `HmetaSnap`)

Yes. The claimed triples are about Go code that reaches the backend only through its batch lock and read
transaction:
- the cluster's rows: `MustSaveMemberToBackend`, `MustSaveClusterVersionToBackend`, `MustSaveDowngradeToBackend`, which
  are `LockInsideApply`/`UnsafePut`/`Unlock` (`storage/schema/membership.go:59`, `:149`, `:163`);
- the meta reads: `RLock`/`UnsafeRange` on `readTx`.

The backend's mode is ghost: it decides how a commit point gets its certificate (`certK_get`), not what the Go code
does. A commit inside one of these calls (`Unlock`'s, `batch_tx.go:355-356`) uses the certificate law the backend
itself carries in `isBackend`. The caller of the cluster row supplies none: `batchTxBuffered.Unlock.spec`'s text does
not change under (W-real) (§13.3).

So the extra claims hold if the backend's own proved specs (`Unlock`, `unsafeCommit`, the commit accessors) are
re-proved under B1's update-form law. That is B1's proof obligation, not trust. If it failed, the four would be
unprovable, not false of Go. No program can tell the two modes apart, so no counterexample along this line exists.

### B2/B3 at the defaults

Nothing new is claimed.

### What a restatement may claim, checked against Go

For when someone writes the restatement. At allocation, `consInv`'s state is `⟨k, p := γA.m0.1, eff := 0, false⟩`
(`InvBoot`'s `Hthr`; restart `k ∈ {m0.1, 0}`). So the link needs `0 ≤ ai0+|A| ≤ m0.1`, the eighth of `γs.st` at
`(kvModel γr.kv A, pd)`, and `srvRLogLb γr.raft A`.

- **First start:** `m0 = (0,0)` (`HmEmpty`, `m0_of_metaEmpty`) and the KV is empty (`HD`), so `A = []`, `ai0 = 0`.
  True of Go: `bootstrap` writes no KV, and its commits store no consistent index, because `unsafeUpdateConsistentIndex`
  never stores 0 (`storage/schema/cindex.go:102-104`).
- **Restart:** the stored index and the KV image are already the contract's premises: `metaIs D γA.m0` with
  `γA.m0.1 = i`, and `imageRestAt γk γ.boot i L D`, `mvccImage D (kvModel γk A) …`. The post can pass `A` through. It
  needs `γr.kv`'s model to agree with `γk`'s and `A` to be a committed prefix in `γr.raft`. Both are facts the caller
  has (or must be given as premises), not facts about Go. `bootstrap` on restart does not move the stored index or the
  KV before returning: `catchUpWithBackend` saves only above the WAL's commit, which `i ≤ σ.commit` excludes
  (`bootstrapRestartContract`'s docstring), and the post-lock hook is not installed yet.
- **`srvRowBody`'s boot arm** (`dghostVar γw ½ false`) is pure ghost state. The row `□ Ir m` (`srvImgIr`) holds two
  invariants that do not depend on the data, so it holds at every `m` the hook stores. Neither claims anything of Go.

The Go fact under all this is that the disk's KV is the image of the committed prefix ending at the stored consistent
index. That fact is what the restart premise and the crash payload (`bkImgAny`) rest on, and what `kbIcLaw_srvICF` must
prove at each commit. It is checked next.

## 4. The Go check: what a restarted server reads, at each crash point

### The mechanism, at the pin

- The consistent index is stored only by the pre-commit hook. `unsafeCommit` calls `hooks.OnPreCommitUnsafe(t)`
  (`backend/batch_tx.go:384`), which is `indexer.UnsafeSave(tx)` plus the dirty `ConfState` (`storage/hooks.go:45-54`).
  `UnsafeSave` reads `consistentIndex`/`term`/`raftTerm` under `pairMu` (`etcdserver/cindex/cindex.go:142-150`). It runs
  in the same bbolt transaction that `t.tx.Commit()` (`batch_tx.go:291`) then commits.
- The in-memory index moves in only three places:
  - the post-lock hook, at the first `LockInsideApply` of the entry being applied (`batch_tx.go:111-121`,
    `etcdserver/server.go:2491-2497`: `applyingIdx > UnsafeConsistentIndex()` gives `SetConsistentIndex(applying…)`),
    where `applyingIndex` is set by the apply loop before the entry (`server.go:1951`);
  - `applyEntryNormal`'s deferred step, for an entry that took no `LockInsideApply` (`server.go:1985-1992`);
  - a refused conf change (`server.go:2054-2057`).
- Every commit (`batchTx.Commit`/`CommitAndStop`, `batchTxBuffered.Commit`/`CommitAndStop`, `Unlock`'s, the timer's
  `b.batchTx.Commit()` at `backend.go:478`, `ForceCommit` `backend.go:380-381`) holds `batchTx.Mutex`. A writer holds it
  from `LockInsideApply` to `Unlock` (`kvstore_txn.go:177` to `:216`). So no commit falls inside one session.
- **One session per entry.** In the server's configuration, every entry's backend writes fall in one
  `LockInsideApply` session. I listed every `LockInsideApply` caller (`grep`, non-test):
  - `mvcc` `Write` (`kvstore_txn.go:177`): `Put`/`DeleteRange`/`Txn`, one session per request. Lease attach/detach is
    in memory.
  - `lessor.Revoke`: the keys' `DeleteRange`s and `UnsafeDeleteLease` in one write txn (`lease/lessor.go:343-361`).
  - `persistTo` (`lease/lease.go:55-61`): a grant, one session.
  - membership (`schema/membership.go:59`, `:78`, `:149`, `:163`): one session per member, version or downgrade write.
  - auth (`schema/auth.go:109`), alarm (`schema/alarm.go:54`, `:70`): one per request.
  - `SetScheduledCompact` (`mvcc/store.go:38-42`, from `kvstore.go:213`): a compaction request's one session.
  - `SetFinishedCompact` (`mvcc/store.go:50-54`) has no caller at the pin: the compaction goroutine uses
    `UnsafeSetFinishedCompact` under `LockOutsideApply` (`kvstore_compaction.go:56`, `:70`), which runs no hook. So
    **no goroutine other than the apply thread moves the index.** (I checked this because a hook call from the
    compaction goroutine would race `applyingIndex` ahead of entry `j`'s writes. It does not happen.)

### The crash points

Write `j` for the entry being applied and `m` for the stored index of the last commit before the crash.

1. **Crash before the bbolt commit** (during `j`'s session, after `End`'s bump `kvstore_txn.go:214`, or anywhere before
   `:291`). The disk is the last commit: meta `(m, term(m))` written with that commit's KV. Every KV session unlocked
   before that commit belongs to an entry `≤ m`: its first `LockInsideApply` moved the index to it, and the index only
   grows. Every entry `≤ m` with KV writes had its session unlocked before the commit: the index reached `m` only at
   `m`'s first lock, and `m`'s session holds the lock until its `Unlock`. So KV = image of the prefix through `m`. On
   restart `eff = 0`, `p = m0.1 = m`, `A` = the prefix through `m`: the link holds, and `metaTMR`'s `metaIs S m` holds.
   Entries `> m` are re-applied: `server.go:1948` applies with `ApplyBoth` only above the loaded index.
2. **At the bbolt commit** (`batch_tx.go:291`; bbolt's atomic meta-page switch). The disk is the old state (case 1) or
   the new one. In the new one the meta is `(j, term(j))`, from the hook at `:384` in the same transaction, and the KV
   includes `j`'s writes: the session's `Unlock` wrote them to the bbolt transaction (`UnsafePut` writes both the
   transaction and the buffer, `batch_tx.go:408-410`; the read buffer's write-back `:330-334` is in memory only). So
   KV = image through `j`. The link holds (first disjunct at the restart's state) and the row holds.
3. **Between the write-back and the commit** (`:334` to `:376`; the readers drained by `readTx.reset()` at **`:397`**,
   not `:391`, which is the rollback goroutine `:391-396`; the next read transaction begins at **`:404`**, not `:403`).
   Nothing reaches the disk in this window: the write-back is to `readTx.buf`, and bbolt has not committed. Same as
   case 1. (This window is where §13.3 found (W-real)'s write-back placement unsound, for in-memory readers; it does not
   affect the disk.)
4. **Within an apply that touches no KV** (a lease grant, auth, alarm, member write, or a write `Txn`/`DeleteRange`
   with no change: `End` bumps nothing, `kvstore_txn.go:211-215`). The hook moves the index to `j` at the session's lock.
   A commit stores `(j, term(j))` with the KV unchanged. KV = image through `j-1` = image through `j`, provided the
   model's step for such an entry is the identity (Q3's fact `kvModel (A ++ [m]) = kvModel A`). So Q3's identity is
   what Go does. For entries with no session at all (an empty raft entry, a quota/auth refusal before any lock), the
   index moves at the deferred step (`server.go:1985-1992`), after the entry is done. A commit then stores `j` with the
   KV unchanged: the same.

### The coordinator's case: one entry spanning several sessions

Above, no entry kind in the server's configuration has two `LockInsideApply` sessions. The two near misses:

- **Conf change.** `applyConfChange` calls `s.beHooks.SetConfState(…)` (`server.go:2068`), which only marks the
  `ConfState` dirty (`hooks.go:56-61`, no lock), then `AddMember`/`RemoveMember`/`PromoteMember`, whose backend write
  (`cluster.go:403`, `:433`) is the entry's first and only `LockInsideApply`.
  - A timer commit in between stores `(k-1, …)` with the members bucket at `k-1` and the `ConfState` at `k` (the
    flush at `hooks.go:49-53`).
  - After a crash there: the link's index is `k-1` and the KV is unchanged (the identity), so the link holds at
    `A` = the prefix through `k-1`. `metaTMR`'s `metaIs S (k-1)`, `srvCIPair` and the term rows are unchanged. The row
    `□ Ir` does not depend on the data.
  - The stored `ConfState` one ahead is known and admitted: `nonissues/etcd-confstate-ahead-of-consistent-index.md`
    (its Go test replays entry `k` correctly), and the weakened row `confRowW` (`InvCrashImage.lean:78`), which
    `kbIcLaw_srvICF`'s conf row must use (§13.6 lists it).
  - No intermediate commit stores `k` with `k`'s member write missing: the index moves only at that write's lock.
- **`LeaseCheckpoint`.** Its applier calls `lessor.Checkpoint` once per checkpoint in the request
  (`etcdserver/apply/backend.go:99-107`), and each call may `persistTo` (`lessor.go:375`), one `LockInsideApply`
  session each. A timer commit between two of them would store `k` with only some of the leases'
  remaining TTLs persisted, and the entry would not be re-applied. That is lease-bucket data, not KV, so the link and
  the row are unaffected. It is out of scope anyway: no checkpointer is installed (`NewServer.spec` turns the feature
  off, `InvBoot.lean`'s 2026-11-12 note), so no member proposes such an entry. If the feature is ever turned on, the
  rest image (`restModel`'s lease rows) needs a row like `confRowW` for it.

### Caveats (existing, not introduced by B2/B3)

- **Compaction.** The compaction goroutine deletes KV revisions in `LockOutsideApply` batches with `ForceCommit`
  (`kvstore_compaction.go:55-95`). On restart, `restore` resumes an unfinished one (`kvstore.go:412`), inside the boot
  window. These commits store whatever index is current. The physical KV then differs from the uncompacted image of
  the prefix. That is for the image's compaction parameters (`crev`/`u`, "#7-cmp's Freeze") to admit. It does not
  depend on B2/B3.
- **The boot window** (`bootstrap` → first apply). `NewServer` installs the post-lock hook at `server.go:410`, after
  `NewLessor` (`:345`), `mvcc.New` (`:367`) and `NewAuthStore` (`:370`). So the construction's sessions do not move the
  index, and the window's commits (the timer's, the stores') store `m0.1` again, or nothing at `0`. The KV is unchanged
  but for the resumed compaction above. This fits `srvRowBody`'s boot arm, which claims nothing of the data, and the
  link at `eff = 0, p = m0.1`.
- **Index above the WAL.** The leader applies before its own `Save`, so the index can be above the WAL's commit. The
  link's `srvRLogLb γr.raft A` is the cluster's committed log, not the local WAL's, so it is unaffected. This is already
  `InvCrashImage.lean:10-14`'s first crash row.

**Outcome:** at every crash point asked about (before the commit, at `:291`, between `:334` and `:376`/`:397`, and
within an apply with no KV writes), etcd's restart reads a stored `(i, term)` whose KV bucket is the image of the
committed prefix ending at `i`, possibly with a `ConfState` one change ahead. That fits `consInv`'s link (first
disjunct, `A` through `i`) and `metaTMR`'s row. No crash schedule falsifies a claim B2/B3 would add.

## 5. Line-number corrections to §13 (at the pin `d60ae0595`)

- §13.3 and §13.8: `readTx.reset()` is `batch_tx.go:397` (`:391` is the rollback goroutine); the new read transaction
  is `:404` (not `:403`).
- §13.3 check 1: the timer's commits are `backend.go:474` (`CommitAndStop`) and `:478` (`Commit`), not `:471`/`:475`;
  `ForceCommit` is `:380-382`.

## 6. What must happen before B2/B3 land

The four axioms need an explicit restatement before B2/B3 can serve the crash instance. It is not in §13:
- `bootOk`/`bootOkR`'s `#Hcons` at `ixLink`;
- `Hnew`'s and `HmetaSnap`'s `metaTMR` at the server's row, with `HmetaSnap` `∀ Ir` (otherwise a snapshot-installed
  backend's `Pk` cannot carry the row);
- the names the row and link need: taken as parameters with premises (T10's option (i)), or bound late through a ghost
  name (option (ii));
- `srvRowBody` existential in `kv`/`γm`;
- `srvShare`'s self-reference resolved.

Also, all four give a plain-mode backend (tag `none`). The crash-mode open that makes `kbIcLaw` matter is a further
restatement (`notes/axiom-review/openbackend-crash.md`). That text, not §13's, is what (c) would have to review for
B2/B3. §4 says what it may claim and stay true of Go.

Not tried: a Lean counterexample (nothing false was found to prove), and a Go test of the four crash points. They
follow from the code read above and from the nonissue's existing test for the conf-change window.

Not edited (the rules of this review): `notes/audit.md`'s rows, `notes/axiom-review/README.md`'s index, `notes/STATUS.md`.
