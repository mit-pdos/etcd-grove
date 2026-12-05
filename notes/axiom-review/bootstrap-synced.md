# The bootstrap axioms under `metaR`'s synced mark (bootstrap-synced, 2026-12-05)

A non-author review by the `axiom` skill of the four `bootstrap` trust-boundary axioms whose meaning
(not their text) branch `i88-b9/2026-12-04` (head `cf02d499ed`) changes: their posts hand out the backend,
whose sealed `isBolt` holds `db.metalock`'s lock invariant `metaR`, which gained a conjunct. The worktree
was only read. Nothing was built and no Lean counterexample was attempted, because no attack reached a
state where the conjunct is false. The Go evidence is the translated bbolt fork read at its pin
(`upamanyus/bbolt@908460147c60`, a scratch clone; `Code/go_etcd_io/bbolt.lean` checked against it)
and etcd's backend as translated (`Code/go_etcd_io/etcd/server/v3/storage/backend.lean`,
`Code/go_etcd_io/etcd/server/v3/etcdserver/chunk0.lean`).

## Axioms reviewed

- `bootstrap.wp_proofOne` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapOne.lean`; spec
  `Spec/.../etcdserver/bootstrapOne.lean`, `specOne`): a first start, one member.
- `bootstrap.wp_proof_dist` (`bootstrapDist.lean`, `specDist`): a first start, distributed.
- `bootstrap.wp_proofUnserved` (`bootstrapUnserved.lean`, `specUnserved`).
- `bootstrap.wp_proofRestart` (`bootstrapRestart.lean`, `specRestart`): a restart over an existing data
  directory (a backend file left by an earlier run, maybe a process kill or a power loss).

Their statement texts are unchanged on the branch. Only the docstrings gained a note naming the F1
dependency (the `#88 B9` sentence).

## The new conjunct

`metaR` (`Proof/go_etcd_io/bbolt/Inv/Locks.lean`) gained a parameter `S : Nat → IProp GF := syncedB B` and
the conjunct `S C.txid`, where `C` is the committed state (`ghostVar B.cur`). By default it is
`syncedB B C.txid`.

`syncedB B ν := ∃ o, cnReg B o ∗ syncedM o ν` (`Proof/go_etcd_io/bbolt/Inv/State.lean:74`) depends on the
mode:
- **Crash mode** (`o = some g`): `syncedE g ν = monoNatLbOwn g.sy ν`, a lower bound on the crash invariant's
  synced mark.
  - The mark's authority is in the crash invariant's client resource `bR` (`Inv/BFile.lean:356`).
  - `bRFacts` bounds the mark by `a.prev.txid` (`BFile.lean:66`), and the mark advances only when the
    phase moves from committing to idle at the second `fdatasync`.
  - So `syncedB B C.txid` means: version `C.txid`'s meta page is durable (`BDur` of the idle state).
- **Outside crash mode** (`o = none`): `syncedM none ν = True`. So `syncedB` is trivially true, given
  `cnReg B none`, which is persistent and minted by `Open` in `bMode`'s `none` arm (`Inv/Bolt.lean:117-119`).
  The claim "trivially true outside crash mode" is confirmed.

Which mode applies (`bMode`, `Inv/Bolt.lean:115-121`):
- Crash mode is `some` only with `⌜FsNoErr⌝` and `bSyncs`.
- The `none` arm records `db.NoSync ↦□ ns`, `db.NoGrowSync ↦□ ngs` and `FsNoErr → ns ∨ ngs`.
- So crash mode means `NoSync = NoGrowSync = false` and a file system that never fails. `FsNoErr` is a
  proposition of the semantics (`GooseLang/Ext/Fs/FsNoErr.lean`), not of a run.
- `NoSync`/`NoGrowSync` are persistent points-tos. Nothing writes them after `Open`: bbolt sets them once
  (`db.go:191-192`), and etcd only sets `bolt.Options` fields (`backend.lean:544-546`).

The question: whenever `metalock` is free while the backend the axioms hand out is alive, has the committed
version's meta `fdatasync` finished (in crash mode)?

## Per-axiom verdict

| axiom | verdict |
|---|---|
| `bootstrap.wp_proofOne` | **survives** |
| `bootstrap.wp_proof_dist` | **survives** |
| `bootstrap.wp_proofUnserved` | **survives** |
| `bootstrap.wp_proofRestart` | **survives** (depends on F1 and on `Open`'s early sync, c5a6065/2f6fcff) |

No counterexample was found.

### Why: every point where `metalock` becomes free (bbolt fork at `9084601`)

`metalock` is taken at `db.go:522` (`loadFreelist`), `:895` (`Close`), `:1003` (`beginTx`), `:1058`
(`beginRWTx`), `:1087` (`removeTx`) and `tx.go:616` (`writeMeta`). Only `writeMeta` changes the committed
version.

1. **The first time the invariant exists** (`Open`, `db.go:182-361`). The order is:
   - `init` (fresh file) or `getPageSize` (existing file);
   - `poisonInvalidMeta` and `fdatasync(db)` under `!db.readOnly && (!db.NoSync || IgnoreNoSync)`
     (`:304-316`; `IgnoreNoSync` is `GOOS == "openbsd"`, false on Linux);
   - only then `mmapUnlocked` (`:328`), and from the mapping the newest valid meta becomes `C`.

   So in crash mode `C` is read from a whole, synced file. Nothing writes the file between that sync and
   the first commit. `Open`'s proof mints the mark exactly there: `bMeta_syncedB` (`Open/Core.lean:348`,
   `Inv/BFileSynced.lean:42`), then `sync.init_Mutex (metaR …)`.

   This holds for a fresh file (`specOne`, `specDist`, `specUnserved`). It also holds for a restart whose
   file holds a meta that was written but never synced: a process killed between `writeMeta`'s `pwrite` and
   its `fdatasync` leaves that meta in the page cache, and `Open`'s sync makes it durable before it becomes
   `C`.
2. **`Open`'s freelist commit** (`:344-355`) is a `Tx.Commit`, so case 4 covers it. etcd skips it anyway:
   `boltOpenOptions` has `NoFreelistSync: true` (`backend.lean:3842`).
3. **`beginTx`, `beginRWTx`, `removeTx`, `loadFreelist`** read the meta or the freelist under `metalock`
   and write no meta page. `C` is unchanged, and the mark is persistent.
4. **`Tx.Commit` → `writeMeta`** (`tx.go:601-631`):
   - `metalock.Lock()` (`:616`);
   - `writeAt` of the meta page (`:617`), the commit point;
   - `fdatasync` (`:624`) if `!NoSync`;
   - `metalock.Unlock()` (`:630`).

   The error arms unlock early (`:618` after a failed `writeAt`, `:625` after a failed `fdatasync`). Both are
   refuted in crash mode (`FsNoErr`). Outside crash mode the mark is `True` (the proof's arm,
   `Tx__writeMeta.lean:403-412`).

   The translation has the same shape (`Code/go_etcd_io/bbolt.lean:13492ff`: the `Unlock` of `metalock`
   after the `NoSync`-guarded `fdatasync`, and one in each error arm). The data pages were synced before, in
   `tx.write` (`tx.go:574`).

   The proof follows the code:
   - the commit step's closer hands back `metaR` with `S` weakened to `syncedB ν ∨ ⌜ν = C'.txid⌝`
     (`Tx__writeMeta.lean:88`);
   - after the sync, `bMeta_syncedB` gives `C'`'s mark (`:320`);
   - `metaR_synced` (`:321`) restores `metaR` before the unlock.
5. **`Close`** (`db.go:891ff`) takes `metalock`, syncs a writable, syncing database (`:905`, W5), and leaves
   `C` unchanged (`cl := true`). The mark stays.
6. **`DB.Sync`** (`:1297`) only adds a sync.
7. **Data pages** never touch the meta pages 0 and 1. So no write changes `C` outside `writeMeta`.

### What `bootstrap` does with the backend before and after the post

- **`bootstrapBackend`** opens the backend through `backend.New` → `newBackend` → `bolt.Open`. On the
  options:
  - `bopts.NoSync = bopts.NoGrowSync = bcfg.UnsafeNoFsync` (`backend.lean:436-560`).
  - `UnsafeNoFsync = true` puts the database outside crash mode, where the conjunct is `True`.
  - `MmapFlags = MAP_POPULATE` and `NoFreelistSync = true` (`backend.lean:3842`) change no sync.
  - `Mlock` and `FreelistType` change no sync either.
- **Commits.** Every later commit, from bootstrap's own writes (meta bucket, consistent index, schema) and
  from the batch run loop after the post, goes through `Tx.Commit`, so case 4 applies. That proof is
  closed: no bbolt line in `etc/tcb-baseline.txt`.
- **`maybeDefragBackend`** (`chunk0.lean:1616`, `:1665`) calls `be.Defrag()` when
  `BootstrapDefragThresholdMegabytes` is set.
  - etcd's defrag writes into a temporary bbolt opened with `boltOpenOptions`, so `NoSync` is false.
  - It closes the old database (case 5), renames the temporary file over the path, and reopens with
    `b.bopts`. That `Open`'s early sync is case 1, so the new instance's committed version is synced
    before its `metalock` is ever free.
  - The old instance keeps its mark: it is closed, and its txid does not change.
- **Restart's snapshot swap** (`recoverSnapshot` → `RecoverSnapshotBackend`) closes the old backend (case 5),
  renames `<index>.snap.db` to `db` and opens it (case 1). Whether the rename itself is durable is a
  directory-entry question, not the meta-sync conjunct, and is out of scope here.
- **`openBackend`'s 10-second timeout** only logs and keeps waiting for the same `Open`.
- **Two instances on one file** are excluded by `flock` (`db.go:257`): a second exclusive `flock` on a new
  open file description blocks, even within the process. `bootstrap` never has two open at once.

### Attacks tried

1. **A reader sees an unsynced commit** (`issues/bbolt-reader-sees-unsynced-commit.md`'s shape: `View`
   between a commit's meta `pwrite` and its `fdatasync`, then a power loss).
   - At `9084601` the reader's `beginTx` blocks on `metalock` until `:630`. Closed by F1.
   - Before F1 (`metalock.Unlock()` right after `writeAt`), `metalock` was free while `C'` was unsynced,
     and this conjunct would be false. See "F1 dependency".
2. **Restart after a kill between `pwrite` and `fdatasync`, then a power loss**
   (`issues/bbolt-open-unsynced-meta-kill-then-power-loss.md`). Closed by `Open`'s sync before mapping
   (c5a6065, moved early by 2f6fcff).
3. **A failed `fdatasync`** (EIO) unlocks with `C'` unsynced and visible. In that run `FsNoErr` is false, so
   crash mode is off and the conjunct is `True`.
   - This is a real Go behaviour the crash guarantees exclude by design (`FsNoErr` is a premise of crash
     mode), not a defect of this conjunct.
4. **`NoSync`/`NoGrowSync` set after `Open`.** Both are persistent points-tos fixed at `Open` (`bMode`), and
   neither etcd nor bbolt writes them later. A client that wrote them would have no triple. With
   `UnsafeNoFsync` set from the start, crash mode is off.
5. **Defrag, `MmapFlags`, `NoFreelistSync`, `PreLoadFreelist`/`loadFreelist`, `Close`/reopen, snapshot
   swap:** covered above. Each either leaves `C` unchanged or comes with a fresh `Open` whose sync comes
   before its mapping.
6. **A torn meta in the page cache at restart.** A torn meta fails its checksum, `poisonInvalidMeta` keeps
   it invalid, and the sync makes the chosen (older) meta durable. So `C` is still synced.

## F1 dependency

The conjunct is true of the translated fork because of F1 (`upamanyus/bbolt@9084601`, branch
`goose-lean-metasync`; `etc/goose.py`'s `rev`): `writeMeta` holds `metalock` from the meta `pwrite` through
its `fdatasync`.

- Without F1, `metaR` could not be re-established at the old unlock point (`C'` advanced, mark not yet
  raised). `Tx.writeMeta.wp_proof` would fail.
- A pin bump that drops F1 therefore breaks a proof. It does not silently make these axioms false: the
  axioms' posts only carry what the proved `bolt.Open` and `Tx.Commit` maintain.

The restart arm also depends on `Open`'s early `fdatasync` (c5a6065/2f6fcff). It is equally proved, inside
`Open.wp_proof`.

The branch's docstring sentence ("exactly what the proved `bolt.Open` mints, and true of the translated
bbolt fork only by its F1 fix") matches the code. It could add "and, at a restart, by `Open`'s early
`fdatasync`".

## Verdict

All four axioms survive. In crash mode, `metalock` is free only:
- after `Open`'s `fdatasync` that comes before the mapping (fresh file, restart, or defrag's reopen), or
- after `writeMeta`'s meta `fdatasync`, with F1.

Outside crash mode, `syncedB` is `True`. Nothing in `bootstrap` (backend options, defrag, snapshot swap) opens
a path around either. No Go or Lean counterexample.

## README row

| [bootstrap-synced](bootstrap-synced.md) | `bootstrap.wp_proofOne`, `wp_proof_dist`, `wp_proofUnserved`, `wp_proofRestart` under #88 B9's `metaR` conjunct `syncedB B C.txid` (the committed version's meta `fdatasync` finished whenever `metalock` is free), reached through the backend's sealed `isBolt` | **all four survive** (2026-12-05, non-author review, by reading the fork at `9084601` and etcd's translated backend; no Lean run): `Open` syncs the whole file before mapping it (c5a6065/2f6fcff: fresh, restart after a kill before the meta sync, defrag's reopen), `writeMeta` holds `metalock` across the meta `fdatasync` (F1), and the error arms are refuted by `FsNoErr`, which crash mode requires; outside crash mode `syncedB` is `True` (`cnReg none`); etcd's `UnsafeNoFsync`/`MAP_POPULATE`/`NoFreelistSync` change neither; dependency: F1 plus `Open`'s early sync, both inside proved bbolt code |
