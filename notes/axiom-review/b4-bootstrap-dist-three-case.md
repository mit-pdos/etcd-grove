# Review: `bootstrap.wp_proof_dist` over the three-case `wal.bootResLeftD` (B4 S17, 2026-12-04)

Independent adversarial review (Upamanyu's condition 2, #50 comment 7416967665), by the method of
`.claude/skills/axiom/SKILL.md`. Read only. No counterexample program was written, because no attack got far
enough to need one.

**Under review**, at `etcd-crash-b4/2026-12-04` `0cc28fbe2d`:
- `axiom bootstrap.wp_proof_dist` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean`, docstring with
  the B4 S17 sentence) and its statement `bootstrap.specDist`
  (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapDist.lean`). The precondition is `wal.bootResLeftD cfg` and the
  post is `err ≠ nil ∨ bootOk …`;
- `wal.bootResLeftD`, `memberAreasLeft`, `walAreaBlankA`, `walAreaUnnamedA`, `dataAreaLeftA`, `dataLeft`, `dbLeft`
  (`Proof/go_etcd_io/etcd/server/v3/etcdserver/BootLeft.lean`).

There are three cases:
- (A) `walAreaFreshA ∗ dataAreaLeftA false`;
- (B) `walAreaBlankA ∗ dataAreaLeftA true`;
- (C), new: `walAreaUnnamedA ∗ dataAreaLeftA false`.

**Go** is the etcd fork at the pin `d60ae0595` (`etc/goose.py:593`, read in `/shared/tmp/b4go/etcd`). **bbolt** is at
`c7bf5a9` (`etc/goose.py:350`). Note that `.lake/go-src/bbolt` is stale at `7d335aa`; this review read `db.go` at
`c7bf5a9` from the clone in `etcd-grove-k12a`.

## Verdict: SOUND WITH CAVEATS

No attack produces a Go run that meets the precondition and then either panics or returns `nil` without
`bootOk`'s fresh-start form. Case (C) holds for a reason that does not depend on reachability. With an unnamed blank
WAL and the data directory at a pre-`Create` shape, `bootstrap` runs either case (B)'s discard path or case (A)'s run.
Which one it runs depends only on whether `wal.Exist` sees a `.wal` name at `dir`. Both runs are correct for every
data state that `dataAreaLeftA … false` admits. The caveats below are conditions the axiom's truth rests on. They
are not defects of the text.

## The claim, in plain words

Given (C), `bootstrap` takes the first-start branch. It either returns an error or returns the `bootOk` of fresh
areas: a new member over a backend with an empty meta bucket, and a new, named WAL.

`walAreaUnnamedA` is `walAreaBlankA` with `walFilesR` unfolded and `walNamed a.dir i` dropped. What remains still
gives:
- the current incarnation `i` with history exactly `[]`: `walDiskAtI` = `walDirIsI … (some d)` pins `incOf I dir = i`
  (`storage/wal/Ghost.lean:542-550`), and `walDurLe` makes `H`, `cut` and `metadata` equal to the real WAL's
  (`GooseLang/Ext/AbsDisk/Specs.lean:176-178`). `walSrvHist d.H = []` forces `d.H = []` (`storage/WalRecs.lean:106`);
- `cut = 0`;
- Create's metadata (`walFilesFactsC`, `OpenWalDefs.lean:73`);
- the never-torn wand;
- the free lock token;
- the area's no-I/O-error instance (`WalA.sat`, `cov`, `satL`: `storage/WalRecs.lean:144-146`).

## What Go does on case (C)

`bootstrap` (`server/etcdserver/bootstrap.go:52`) runs these steps in order:
1. `TouchDirAll` on the data and member directories (`:63-69`), then `bootstrapSnapshot`'s `TouchDirAll(snap)` and
   its removals of `tmp*`, `db.tmp*` and `*.snap` (`:242-282`). The WAL directory is never touched.
2. `wal.Exist(WALDir)` (`:76`). This is `ReadDir(dir, WithExt(".wal"))`: on an error the answer is
   `!ErrNotExist`, otherwise whether any `.wal` name was found (`storage/wal/util.go:36-42`).
3. **If `Exist` is true**, `Unsaved` runs (`:87`), then `removeBackendDurably` (`:91`, body `:284-302`), then
   `Discard` (`:94`, `storage/wal/unsaved.go:103-121`), and `haveWAL = false`.
4. **If `Exist` is false**, the run goes straight to the fresh branch.
5. In both cases: `bootstrapBackend(cfg, false)` (`:101`), then `bootstrapCluster` (no write), then
   `bootstrapStorage` → `bootstrapNewWAL` → `wal.Create` (`:869-874`). **A `Create` error is a `Logger.Panic`
   (`:873`)**, so the axiom needs `Create` to succeed whenever it is reached.

## Attacks tried

### 1. A crash in `Create`'s rename-to-fsync window, then each `Exist` answer. Fails.

`Create` does the following, in order:
- preallocates the segment and writes the CRC, metadata and snapshot-0 records;
- fdatasyncs them through `SaveSnapshot` (`wal.go:208-213`);
- **fsyncs the temporary directory** (`:220-230`, the fork's fix);
- renames it to `dir` (`renameWAL`, `:232-241`, `:360-380`);
- fsyncs the parent (`:247-279`).

A kill or power loss after the rename leaves the blank WAL either at `dir` with its `.wal` entry durable, or still at
`dir.tmp`. Between `bootstrapBackend` and `Create`, nothing writes the backend except `CreateMetaBucket` and the
hooks at index 0, so the data is at a pre-`Create` shape.
- **WAL at `dir`:** `Exist` is true. `Unsaved` reads the three records, then the preallocated zeros as `io.EOF`, and
  returns `(true, nil)` (`unsaved.go:36-94`; the read is `O_RDONLY` with no lock, `wal.go:514-522`). The backend is
  removed (or found absent, `bootstrap.go:286-290`) and `Discard` renames the WAL to `dir.tmp` and syncs. This is
  case (B)'s path.
- **WAL at `dir.tmp`:** `Exist` is false (ENOENT). This is case (A)'s run. `Create`'s `RemoveAll(dir.tmp)`
  (`wal.go:141-147`) deletes the old blank WAL.

Neither run ever opens the backend with data beyond a pre-`Create` shape.

### 2. A crash inside `Discard` (unnamed again through `Discard`'s AU₁). Fails.

`Discard` runs only after `removeBackendDurably` has returned `nil`, so `db` is absent and durably so (unlinked,
then `member/snap` fsynced). A power loss that reverts the rename leaves the WAL at `dir`, giving attack 1's first
arm with `db` absent. A kill that keeps it leaves the WAL at `dir.tmp`, giving the second arm. Both data states are
`dbLeft`'s "absent".

### 3. A crash inside `removeBackendDurably`. Fails.

The WAL is unchanged: named in (B), unnamed in (C). `db` is either still the earlier `db` or gone. In (C) the earlier
`db` was already at a pre-`Create` shape, so any `db` here is too.

### 4. A state the definition admits but Go does not reach: an unnamed WAL with post-`Create` data. Excluded by the text.

This is WN-1's Q1 refutation of dropping `walNamed` from (B). Case (C) pairs the unnamed WAL only with
`dataAreaLeftA … false`, whose `dbLeft` allows:
- an `initLeft` image, only when `blank = false`;
- a database holding `∅`, or only the empty meta bucket (`BootLeft.lean:88-93`).

On `Exist` false, `bootstrapBackend` then opens exactly case (A)'s `db`:
- `needsInit` at `c7bf5a9` re-initializes an `initLeft` file: size at most four pages, every byte zero or
  `initImage`'s, not the whole image, and no `validMetaOverPages`. This matches `bbolt.initLeft`.
- `CreateBucketIfNotExists` is idempotent.
- `schema.Validate` with no storage version returns `nil`.

So `bootOk`'s empty-bucket facts hold in both arms. `walAreaUnnamedA` does not require `d.named = false`. With
`named = true` it is a (B) WAL under the narrower (A) data, which is harmless.

### 5. `Exist` answering false on a present WAL. Fails.

In Go, `Exist` returns false only on ENOENT or when there is no `.wal` name. Because `Create` syncs the temporary
directory before the rename, a `wal` directory that exists always holds its segment's entry. The answer would not
matter anyway. On `Exist` false the fresh branch's `Create` calls `Exist` again, and then `renameWAL` runs
`os.RemoveAll(w.dir)` before renaming (`wal.go:361`). So a WAL present at `dir` is replaced, and the backend was
pre-`Create` in any case.

The opposite case is `Exist` true from a `ReadDir` error with no WAL. It leads to `Unsaved` failing, the restart
branch, then `IsDirWriteable(WALDir)` failing, which returns an error (`bootstrap.go:108-110`). That is allowed.

### 6. `Unsaved` not answering `(true, nil)` on a present blank WAL. Fails, but only under the area's no-I/O-error instance.

This is caveat 1.
- **The answer `false`** needs one of: a first name other than `0-0`, a gap in the sequence, a state, drop or
  snapshot-above-0 record, or a record after an entry (`unsaved.go:46-79`). None of these can occur when `d.H = []`
  and `cut = 0`.
- **The pipeline's `0.tmp`/`1.tmp` files** in `dir` are not `.wal` names, so they cannot cause it either.
- **A torn tail** is excluded by the wand. That is WT-1's attack, and the wand stays in (C).
- **An error** needs a read error, an open error or a CRC mismatch. The CRC is fine (the records are fdatasynced). A
  read or open error would be an I/O error, which `NoIoErr Sio` excludes over `cov`'s every inode.

### 7. Leftovers `wal.tmp` and `wal.broken.*`. Fail.

- **`wal.tmp`**: `Create` removes it (`wal.go:141-147`), and so does `Discard` before its rename
  (`unsaved.go:108`). `walAreaRes` makes the claims under it `ClRanked`, so `RemoveAll` applies.
- **`wal.broken.<time>`**: `cleanupWAL`'s rename (`wal.go:328-345`) is never read by `Exist`, `Unsaved`, `Create` or
  `Discard`. `walAreaRes` covers every `nm.<sfx>` (`BrokenSlot`, `storage/wal/CreateDefs.lean:60,163-170`), so the
  new `bootOk` area claim is not contradicted.

### 8. An older incarnation's fragment standing for a different current WAL. Fails.

Without `walNamed`, could `walDiskAtI a.dir i d` describe a retired `i` while `dir` holds a non-blank WAL? No:
`walDirIsI` asserts `incOf I dir = i` over the program's exclusive `walOwn`, which is half of the ghost variable plus
the token (`Ghost.lean:542-544`, `AbsDisk/Specs.lean:343-345`). `walNamed` is not needed for that pinning. It is the
persistent fact that can also hold of retired incarnations (`walNamed_retired`, `Ghost.lean:1963`).

### 9. The `db` cases crossed with each WAL case. Fails.

- **(A) × pre-`Create` `db`**: approved earlier (`notes/axiom-review/c-i3-bootstrap-left.md`, B4 S1). bbolt
  re-checked here at `c7bf5a9` only for `needsInit`.
- **(B) × any `db`**: `Exist` is true by `walNamed`, and `removeBackendDurably` removes any `db`. Note that
  `os.Remove` on a missing `member/snap/db` returns early: `member/snap` always exists by then, because
  `bootstrapSnapshot` created it.
- **(C) × pre-`Create` `db`**: attacks 1 and 4.

The data directory may lack `member` or `member/snap` only when `blank = false`, and `TouchDirAll` creates them
before `Exist` runs.

### 10. Other programs writing the area or the data directory. Not admitted.

The precondition holds the program's half of the area's names (`walAreaRes`), whose other half is in `walInv`, and
the whole claims on `d`. No step of another program may change these names. This is the same as cases (A) and (B).

## Caveats

1. **`Exist` true needs `Unsaved` to return `(true, nil)`, and that rests on no I/O error.**
   - If `Unsaved` errors on the blank WAL (EIO on the segment's read or open), `bootstrap` only warns and keeps the
     WAL (`bootstrap.go:88-89`). It then takes the restart branch:
     - `recoverSnapshot` finds the snapshot-0 record and `RecoverSnapshotBackend` skips it (`index 0 ≤ 0`,
       `storage/backend.go:118-121`);
     - `bootstrapWALFromSnapshot` and `bootstrapClusterWithWAL` build an empty cluster;
     - `bootstrapRaftFromWAL` builds a raft with no peers;
     - `bootstrap` returns `(b, nil)`, and `bootOk`'s fresh form is false. The metadata's `id`/`cid` are arbitrary
       in (B) and (C), and raft has no peers.
   - The axiom is true only because the area carries `NoIoErr Sio` over every inode (`WalA.sat`/`cov`). This is
     shared with case (B), which was approved earlier, and is not new in (C).
   - `wal.Unsaved.spec` (`Spec/.../wal/Unsaved.lean:50`) promises nothing for `false` or an error. So #85's proof of
     the `Exist`-true arm needs an `Unsaved` no-error form under `FsNoErrAt` of the segments. That is a spec gap,
     not an axiom defect.
2. **`Exist` false needs `Create` to succeed (`Logger.Panic`, `bootstrap.go:873`).**
   - This rests on the same no-I/O-error premise, and on no `ENOSPC` from `Preallocate`. Each
     `wal.broken.*` that a `cleanupWAL` leaves holds a preallocated 64 MiB segment.
   - Shared with case (A).
3. **The docstring's sources of case (C) are slightly narrow.** The docstring says "`Create`'s error-after-rename
   arm (`cleanupWAL`)". There is a second such arm: `renameWAL`'s `OpenDir` failure after a successful rename
   (`wal.go:376-379`). `Create` returns that error at `:238-246` before the `cleanupWAL` defer is installed, which
   leaves the WAL at `dir`. Case (C) covers that state too: `Exist` is true and attack 1's first arm applies.
   - Both arms are unreachable under `NoIoErr`.
   - Inside `bootstrap`, either arm is reachable only through a previous run that hit `Logger.Panic`.
   - Wording only.
4. **Not tried:**
   - a Lean counterexample (no Go run to formalize);
   - the bbolt `initLeft`/`needsInit` converse beyond reading `c7bf5a9`'s `needsInit` (shared with case (A));
   - the internal follow-ups WN-1 lists:
     - the keep slot's unnamed arm (`walAreaUnnamedK`);
     - flipping the data row's `blank` at `Create`'s success;
     - `walNotTornBoot.law` for (C).

   These are untrusted and must hold for #85's or F0's proofs, not for this axiom's truth.

No Go bug found. Nothing for `issues/`.
