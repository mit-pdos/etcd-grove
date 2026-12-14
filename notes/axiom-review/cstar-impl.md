# C★ in Lean: `BoltCrashDb` and `etcdCQ := BoltCrashDb` (review, 2026-11-29)

This is a fresh `axiom`-skill review, independent of the author, of commit `7eb8901bfc` on `etcd-safe-cstar/2026-11-29`. It covers the implementation of option C★, after `notes/axiom-review/cstar-independent.md` reviewed the description.

## What is trusted

- `Spec/go_etcd_io/bbolt/CrashPremise.lean` (renamed 2026-12-05: `Spec/go_etcd_io/bbolt/CrashAssumption.lean`):
  - `DbNamed m i := ∃ j, m.entry j "db" = some (.file i)`;
  - `BoltCrashDb st st' := BoltCrashWhole (DbNamed st'.fs.treeDur) st st'`: the existing `BoltCrashWhole`, scoped to the inodes the crash's durable tree names `db`.
- `Proof/github_com/mit_pdos/etcd_grove/examples/lib/etcdstart/FsExts.lean`: `etcdCQ := bbolt.BoltCrashDb` (was `fun _ _ => True`), and `etcdFsSem := Fs.fsSemWithS etcdSQ etcdCQ`. The crash relation of every etcd example's file-system semantics now excludes crashes that violate `BoltCrashDb`.
- **Not trusted:**
  - lemmas: `boltCrashWhole_anti`, `boltCrashWhole_durCrash`, `boltCrashDb_exists`/`etcdCQ_exists` (F3 of the earlier review), `crashRest_mono`;
  - the restated proofs of `boltCrashRec_crash` and `dbCrash` (F4), which now take `hQ : Q → BoltCrashDb` and `hN : DbNamed V'.now i0`.

## Verdict: SOUND WITH FIXES (documentation, and a guard note), applied

No crash image that a real etcd member on the stock-ext4 configuration can produce is excluded by `etcdCQ`.

**Every way a meta slot is written.**
- **One write in flight over a whole meta, `init`'s bytes or a poisoned page:** a torn image equals one change by value, or validates only by an FNV-64a coincidence.
- **Torn residue of an earlier crash:** `Open` poisons it (fork `db.go:304-314`); a mix with the poisoned page can't validate.
- **Interrupted `init`:** redone with the same output.
- **Two unsynced writes to one slot:** not reached under syncing bbolt, and `etcdSQ` excludes sync errors.

**Every file named `db`.**
- **`member/snap/db`** (`storage/datadir/datadir.go:23`): opened with `NoSync = UnsafeNoFsync`, which no example sets.
- **The snapshot install's `<idx>.snap.db`:** fsynced before its renames (`snap/db.go:39-76`, `storage/backend.go:71`).
- **Defrag's `db.tmp.*`:** `Sync()` and close before the rename (`backend.go:581,591`).
- **No example program names a file `db`;** `mvccfull`'s files are `*-N.db`.

**Other points checked.**
- **Satisfiable at every crash:** `boltCrashDb_exists` holds through `durCrash`, which satisfies `BoltCrashWhole` for any inode set, so the set may depend on the crash's own tree. `CacheOk` holds in every reachable state.
- **No statement becomes vacuous:**
  - narrowing `Q` only removes crash transitions, and some crash always remains;
  - no proof used `Q = True` as a fact (`CrashBootWpGT etcdCQ` in `BootSkel`/`BootBad` only adds hypotheses).
- **The Lean says what the docstrings say.**

**Fixes (all applied):**
- **F1:** stale docstrings describing `etcdCQ` as unrestricted (`NetExtsCrash.lean`, `CrashInterim.lean`, `CrashLaws.lean`, `CrashPremise.lean` (renamed 2026-12-05: `CrashAssumption.lean`)'s header).
- **F2:** "the premise holds trivially" is true only until bbolt reopens a renamed file; from then on it holds by bbolt's argument. Reworded.
- **F3:** cite the environment's restart model (a process restart is a machine crash, `GooseLang/Ext/Fs/Impl.lean`), on which "after a restart no meta write is still under writeback when the poison write reaches the slot" depends. This predates C★.
- **F4:** `etcdFsSem` is shared by `mvccfull`, `etcd/all`, `k8s/all` and `etcd/dist/*`. Its scope rests on a property of the programs that nothing checks, so a guard note is added to `etcdCQ`'s docstring: a program run under `etcdFsSem` must name no file `db` except bbolt's syncing database, or a file synced before it is renamed onto `db`.

**Not tried:** a kernel test of the poison write over a slot still under writeback after a process kill (F3), and checking the leader-side `WriteTo` meta pages byte by byte.

## Builds

At `7eb8901bfc`: full VM build green (31232 jobs). `tcb --check` differs from the baseline only by `sorry wal.restartOk_startRK`, row 3's own work-in-progress `sorry` on `row3-integ`; C★ adds no axiom.
