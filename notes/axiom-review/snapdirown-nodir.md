# `snap.snapDirOwn`'s no-directory fact (F1, commit `e3bc7eb183`, 2026-12-04)

A short review by the `axiom` skill of the trusted statements that reach `snap.snapDirOwn` after commit
`e3bc7eb183` (branch `b1-snapclean/2026-12-04`). It was done at coordinator-E's request (#50 7402337024,
which made such a review a condition of the conjunct; ledger 2026-12-04, "`snap.snapDirOwn`'s claim holds no
directory entry"). The worktree was only read: nothing was built (`lake build` is off limits there) and no
Lean counterexample was attempted, because no attack got as far as a provable triple (Findings). The Go
facts the argument uses were measured, on the stock-ext4 configuration.

## Target

- **The conjunct.** `snap.snapDirOwn` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/snap/Defs.lean`) gains
  `∃ n, Fs.osCommitLb n ∗ ⌜∀ b ∈ .except snapDirNames, b ≠ ".touch" → ∀ K ⊇ {entries of h below n}, ∀ J',
  h.valAfter J K b ≠ some (.dir J')⌝`. In words: in every crash that keeps the claim's committed entries, no
  name of the claim except `.touch` is a directory. The claim covers the snapshot directory's names other
  than `db` and the canonical `<16 hex>.snap.db` names. The commit also adds `snap.snapDirOwnRaw` (the body
  without the fact, for the crash law).
- **Where it lives.** `snapDirInvK` (`api/rafthttp/Net.lean:250`, `@[no_expose]`, sealed by
  `etc/import-all.txt`) holds it inside `inv snapDirN`. Clients see that invariant only as the persistent
  handle `snapDirInvH`.
- **Trusted statements that reach it:**
  - `snap.Snapshotter.SaveDBFrom.wp_proof` (axiom; its pre takes `snapDirInvH`).
  - `snap.Snapshotter.ReleaseSnapDBs.wp_proof` (axiom, `Proof/.../snap/Snapshotter__ReleaseSnapDBs.lean:28`;
    spec `Spec/.../snap/Snapshotter__ReleaseSnapDBs.lean`; its pre takes `snapDirInvH`).
  - The interim `bootstrap` axioms. **The commit adds no note to them.**
    - `bootstrap.wp_proofOne`, `wp_proof_dist` and `wp_proofUnserved` have `bootOk` as their post, and
      `bootOk`'s `"Hsdo"` is `snapDirOwn` (`InvBoot.lean:347`). So these three now *produce* the fact.
    - `bootstrap.wp_proofRestart` takes `snapDirInvH` through `bootstrapRestartContract`
      (`InvRestart.lean:1076-1080`). Its Go body runs `bootstrapSnapshot`'s restart arm on that claim.
  - `NewServer*` (`Spec/.../etcdserver/NewServer.lean`, `Spec/.../examples/etcd/dist/NewServerDist*.lean`).
    These are **theorems, not axioms**: `NewServer.wp_proof` and `NewServer_dist.wp_proof` consume `Hsdo`
    in `snapDir_init` (`Proof/.../etcdserver/NewServer.lean:1384`). Their `Hsdo` note is commentary on a
    proved step, not a trust argument.
- **Go at the etcd pin.** Fork `d60ae05955c4` (`etc/goose.py`), read in `.lake/goose/etcd`:
  - `server/etcdserver/api/snap/db.go:39-98` (`SaveDBFrom`);
  - `snapshotter.go:45-72` (`ReleaseSnapDBs`);
  - `server/etcdserver/bootstrap.go:242-285` (`bootstrapSnapshot`);
  - `client/pkg/fileutil/fileutil.go:36-45` (`IsDirWriteable`), `:49-` (`TouchDirAll`) and `:178-200`
    (`RemoveMatchFile`).

## Claims

1. Holding `snapDirOwn` (and so the invariant) means that, in every crash keeping the committed entries,
   no non-canonical name except `.touch` is a directory. With `HistCoh` and `K` = everything, the same holds
   now.
2. `SaveDBFrom`, `ReleaseSnapDBs` and the restart `bootstrap`'s body open the invariant and close it with
   the fact. Their bodies make no directory under such a name.
3. The first-start `bootstrap` axioms give a `snapDirOwn` that has the fact.
4. Nobody else can step on the claim's names (`NamesCoh.disj`, the claim at `DFrac.own 1`).

## Go facts, measured

The test is `snapdirown-nodir/f1_test.go.txt` (run as `f1/f1_test.go`), in the scratch module `gotest/` (a copy of `examples/go.mod` with the
fork at `d60ae05955c4`). It was run with go1.27.3 on the stock-ext4 configuration, made with
`notes/axiom-review/fs-config/mkfs-mount.sh` (`check.sh`: "is C", kernel 7.0.0-38-generic, ext4 defaults).
All five tests pass; the output is in `snapdirown-nodir/gotest-output.txt`.

| test | what it shows |
|---|---|
| `TestBodiesMakeNoDirectory` | `SaveDBFrom` makes no directory and leaves no `tmp*` file. This covers four indices (one saved twice: the kept file) and a failing reader (temporary file removed). Neither does `ReleaseSnapDBs` below 7. |
| `TestRemoveOfDirectories` | Go removes an *empty* directory at a matched name: `RemoveMatchFile`'s three matchers (`tmp*`, `db.tmp*`, `*.snap`) and `ReleaseSnapDBs` on `5.snap.db/` all `rmdir`. It fails, logs and continues on non-empty ones (`tmpFull/`, `ABC.snap.db/`). This is why, without the fact, the model needs an `rmdir` step, and with it a claim on the child's names. |
| `TestTouchDirectoryProbe` | `TouchDirAll` of an existing directory whose `.touch` is a directory, empty or not, returns `EISDIR` and leaves `.touch` unchanged. `bootstrapSnapshot` then calls `lg.Fatal`, an exit. |
| `TestMkdirAttackPanics` | The attack program's shape (below) panics in Go. |
| `TestSaveDBFromBesideTmpDirectory` | A `tmp*` directory present beforehand is left as it is: `os.CreateTemp` is `O_EXCL` and retries under a new name. |

A search of the fork's `server/` for `Mkdir`, `MkdirAll`, `TouchDirAll`, `CreateDirAll` and `SnapDir()`
finds one directory creation that involves `member/snap`: `TouchDirAll(cfg.SnapDir())` creates `member/snap`
itself, in `member`. The other writes there are files:
- `OpenSnapshotBackend`'s rename of a canonical `.snap.db` to `db`;
- `backend.defrag`'s `os.CreateTemp(dir, "db.tmp.*")`, disabled at boot by
  `BootstrapDefragThresholdMegabytes = 0`;
- bbolt's `db`.

The WAL is elsewhere (`DedicatedWALDir = srvWalDirOf`, a root of its own).

## Attacks

### A1. A client `mkdir`s inside `member/snap` (the coordinator's case)

The program: `os.MkdirAll(sd/tmpX/sub)`, then the restart's cleanup (`RemoveMatchFile` with the `tmp`
matcher, or `ReleaseSnapDBs` on `5.snap.db/sub`), then `if exists(sd/tmpX) { panic }`. Go panics
(`TestMkdirAttackPanics`), because `os.Remove` of a non-empty directory fails. A counterexample would be a
triple for it from the axioms. It fails at the first step, for three independent reasons:

1. **No claim on the name.** `os.Mkdir.specS` (`Spec/os/Mkdir.lean:57`; `wp_osMkdirSGen`,
   `GooseLang/Ext/Fs/TreeSharedMeta.lean:738`) needs `osNames j (.only [b]) (own q) h` outside, plus the rest
   `r` through the atomic update (`q + r = 1`).
   - The whole claim on every non-canonical name of `J` is the invariant's, at `own 1`, and the claims of a
     directory are disjoint (`NamesCoh.disj`). So no client holds a positive `q`.
   - `MkdirAll` and `os.Rename` of a directory into the name (`d/b` the destination) have the same
     premise.
   - The canonical names and `db` are not the fact's names. Their claims are the invariant's
     `snapFree`/`fileAt` (regular files or nothing) and the backend's. No matcher removes them
     (`bootstrapSnapDirClean.spec`'s premise `s ∉ snapDirNames`).
2. **No whole call permission.** A directory operation takes the whole call permission of the path's key
   (`osCallPerm (callKey R d) 1`; `callKey` is the root's, `Ghost.lean:1099`). The data directory's key is
   split for good: 1/2 to the snapshot directory's carve (the invariant's `snapDirOwn` holds a share
   `qc`), and 1/4 to each `restartDir` (`notes/axiom-review/restartdirs-bootstrap-posts.md`, C3). So no
   thread can even call `os.Mkdir` under the data directory while the invariant exists.
3. **No way to close the invariant.**
   - Suppose a proof could open the invariant and see inside it. That needs `import all` of
     `rafthttp.Net`, which `etc/import-all.txt` allows only to `SnapDirCrash`; without it, `snapDirInvK` is
     opaque to the client.
   - Suppose further that the `mkdir` step's AU then took the claim's rest. After the step, the history
     has the entry `mkdir J tmpX J'`.
   - Then `K` = every entry contains every entry below any `n`, and `valAfter J K tmpX = some (.dir J')`.
     So the fact fails for every `n`, and the invariant cannot be closed.
   - An `rmdir` cannot be done in the same atomic step: it is another Go call. So the conjunct itself
     forbids the program, which is its purpose.

The same holds before the invariant exists, between the carve (`bootstrapSnapshot`) and `snapDir_init`
(`NewServer`).
- There `Hsdo` is a plain resource of `bootOk`, and `snapDirOwn` is exposed. So a proof of the first-start
  code can unfold it and take the claim.
- It can still create a directory only with the key's whole permission, which the carve has already
  split.
- To hand `Hsdo` on, it must re-establish the fact. That needs either no directory, or the `rmdir` of it
  *committed*: if the `rmdir` is above every committed bound, a `K` that keeps the `mkdir` and drops the
  `rmdir` breaks the fact.
- Both outcomes are true of the real disk.

The client's program is therefore not provable. **A1 fails.**

### A2. An axiom's post derives the fact falsely

The fact is false of reality only if some body leaves, or can leave after a crash, a directory at a claimed
name. Each body was checked against Go:

- **`SaveDBFrom`** (`db.go:39-98`). Its steps on claimed names:
  - `os.CreateTemp(s.dir, "tmp")` (`:42`): `O_RDWR|O_CREATE|O_EXCL`, a regular file, retried under a new
    random name on `EEXIST`;
  - `os.Remove(f.Name())` (`:55` on error, `:63` after the link): unlink of that file.

  `os.Link(f.Name(), fn)` (`:62`) only reads the `tmp*` name and writes the canonical `fn`. That is not a
  claimed name, and `link(2)` refuses directories anyway. The only names written under the claim are
  file-or-absent.

  The new entries are all above the old bound. For any `K` that keeps the entries below `n`, a name the
  call wrote is a file or absent, and every other name reads as `valAfter` did before, which by the old fact
  is not a directory. The same `n` therefore keeps the fact true in every crash, as the model and the disk
  agree.
- **`ReleaseSnapDBs`** (`snapshotter.go:45-72`). It does `os.Open`, `Readdirnames` and `os.Remove(...)`
  (`:65`), and nothing else. A removal leaves the name absent; it may also `rmdir` an empty directory
  (measured), but the fact rules that case out for claimed names. Canonical names are files or free by
  `snapDirBody`. Absent is not a directory, so the fact is preserved.
- **`bootstrap.wp_proofRestart`**. Its body runs `bootstrapSnapshot`'s restart arm on the invariant's claim:
  - `TouchDirAll` (existing directory: `Stat`, `CheckDirPermission`, `syncDir` of `member`);
  - `IsDirWriteable`, which creates and removes the **file** `.touch` (`fileutil.go:41,44`; `.touch` is
    the one name the fact leaves out);
  - three `RemoveMatchFile`s (`bootstrap.go:251,261,272`), which only remove.

  None makes a directory, so the fact is preserved. `recoverSnapshot`'s `OpenSnapshotBackend` renames a
  canonical name to `db`, neither of them claimed.
- **`bootstrap.wp_proofOne`, `wp_proof_dist` and `wp_proofUnserved`** (the producers).
  - At a first start, `member/snap` is made fresh by `TouchDirAll`. Its probe writes and removes only
    `.touch`, and the cleanups find nothing to remove.
  - Nothing later in `bootstrap` names an entry of `member/snap` other than `db` (`bootstrapBackend`).
  - So the real directory has no subdirectory, now or after any crash.
  - In the model, the stage proof derives the fact (`bootSnap.snapDir_carve`,
    `Proof/.../etcdserver/BootSnapCarve.lean:321`, no `sorry`, from `carveFree` and `valAfter_committed`).
    It derives it from `TouchDirAll`'s committed bound, which covers every entry of `J` but `.touch`'s.
  - The interim axioms equal `bootstrap.spec` under extra premises (`specOne_of_spec` is an `exact`,
    `specDist_of_spec`). The fact therefore rests on proved steps plus the open `?` laws the earlier review
    lists. The commit adds none.

No body leaves a directory under a claimed name, before or after a crash. **A2 fails.**

### A3. The `.touch` gap

The fact leaves `.touch` out. Could a `.touch` directory let some trusted statement go wrong?

- The only code that touches `.touch` is `IsDirWriteable`. On a directory it fails with `EISDIR` and
  changes nothing (measured). `bootstrapSnapshot` then exits through `lg.Fatal`, which is safe.
- No matcher removes it: `bootstrapSnapDirClean.spec`'s matcher premise gains `s ≠ ".touch"`, and all three
  of `bootstrapSnapshot`'s matchers meet it.
- `ReleaseSnapDBs` and `SaveDBFrom` never name it.
- Nobody can create it as a directory anyway (A1).

**A3 fails.**

### A4. Is the fact over-quantified, or cross-world?

The fact ranges over every `K ⊇` the entries below `n`. The extension's crash conclusion,
`RegionCrashed` (`GooseLang/Ext/Fs/NamesGhost.lean`), gives only `K`s that are also closed under `Follows`.
So the fact is stronger than a crash needs. That makes it harder to establish, never easier to misuse.

The fact is a pure statement about the history `h` of a ghost claim held at `own 1`, so it is per
execution. It is not an entailment from persistent cells about an opaque function of a pointer, so it is
not the `crossWorld` shape. `osCommitLb n` is a persistent lower bound and stays valid as the log grows.

## Vacuity

The conjunct is satisfiable in real states:

- **First start.** The directory is fresh and empty. `snapDir_carve` proves the fact at `TouchDirAll`'s
  committed bound. The extension's reuse of a removed directory's inode is the reason the form is "below
  `n`" and not "every `K`": the old entries are all committed, and the latest one of each name leaves it
  absent.
- **Restart after a crash.** `snapDir_crash.law` (`SnapDirCrash.lean`, proved, `snapDir_crash_law_holds`)
  takes the raw right at the crashed tree's own claim, `namesOf V J`, with nothing logged. At `n = 0` every
  `K` gives `boot`, which is the crashed tree. The old generation's fact, through `RegionCrashed`,
  `crashRest_region'` and `snapDirKept`, says that tree has no directory at a claimed name. This is true
  on disk, because nothing ever made one.
- **The `.touch` leftover.** A crash between `IsDirWriteable`'s `WriteFile` and its `Remove` leaves
  `.touch` a regular file. That is excluded from the fact, and it is not a directory anyway. The next
  probe's `O_TRUNC` reuses it.
- **Graceful restart.** The invariant is kept across it, with no crash law; the bodies keep the fact (A2).

## Docstrings (the commit's preservation notes)

All say the right thing. Two have wrong Go citations, and three of the four trusted producers or openers
have no note at all.

1. **`SaveDBFrom`'s axiom** (`Snapshotter__SaveDBFrom.lean`): the line numbers and one operation are wrong.
   - At the pin, `os.CreateTemp` is at `db.go:42`, not `:40`.
   - The `tmp*` name is not renamed: `os.Link(f.Name(), fn)` at `:62` links it (the comment at `:59-61`
     says "Link, not rename").
   - The removes are at `:55` and `:63`, not `:53,58,68`.
   - The older opening of the same docstring also says "(`snap/db.go:37-90`) … renames it to the index's
     path". The function is `:39-98`, and it links.

   Suggested text for the F1 sentence:

   > (F1, 2026-12-04, coordinator-E's OK on #50 7402337024) The body's steps on the `tmp*` name, the
   > invariant's claim (`snap.snapDirOwn`), are a regular file's create (`os.CreateTemp(s.dir, "tmp")`,
   > `db.go:42`, `O_EXCL`) and its `remove` (`db.go:55,63`); its `os.Link` to the index's name (`db.go:62`)
   > only reads it and writes the canonical name, which is not the claim's. None makes a directory, so the
   > claim's no-directory fact (every crash keeping its committed entries leaves no name of it but `.touch` a
   > directory) holds after the call as before.

   In the opening: `(`snap/db.go:39-98`)` and "links it to the index's path (`os.Link`, which keeps a file
   already there)".
2. **`ReleaseSnapDBs`'s spec.** Correct: `snapshotter.go:65` is the `os.Remove`, and with the fact the
   empty-directory case does not arise for non-canonical names. Canonical names are files or free by
   `snapDirBody`, which the sentence does not need to say.
3. **`snapDirOwn`'s docstring** (`Defs.lean`). Correct in substance.
   - `snap/db.go:37-90` should read `:39-98`.
   - "`ReleaseSnapDBs` only removes files" is slightly off: Go's `os.Remove` also `rmdir`s an empty
     directory (measured). Suggest "only removes entries (it creates none)".
   - `snapshotter.go:45-72` and `IsDirWriteable` are right.
4. **`NewServer*`'s `Hsdo` comments.** Accurate, and not trust arguments: those are proved theorems.
5. **Missing notes.** The ledger's condition was "each axiom that receives it says in its docstring why its
   post keeps it". These axioms say nothing:
   - **`bootstrap.wp_proofRestart`** (`bootstrapRestart.lean`) opens the invariant in its body. Suggested
     paragraph:

     > (F1, 2026-12-04) The body's steps on the snapshot directory's claim (`snap.snapDirOwn`, inside the
     > invariant `snapDirInvH` the contract lends) are `bootstrapSnapshot`'s (`bootstrap.go:242-285`):
     > `TouchDirAll`'s probe, a regular file's create and remove at `.touch` (`fileutil.go:41,44`, the one
     > name the fact leaves out), and three `RemoveMatchFile`s (`bootstrap.go:251,261,272`;
     > `fileutil.go:178-200`), which only remove. None makes a directory, so the claim's no-directory fact
     > holds after the call as before.
   - **`bootstrap.wp_proofOne`, `wp_proof_dist` and `wp_proofUnserved`** produce it. Suggested paragraph:

     > (F1, 2026-12-04) `bootOk`'s `Hsdo` carries `snap.snapDirOwn`'s no-directory fact: at a first start
     > `bootstrapSnapshot` makes `member/snap` empty (`TouchDirAll`, `bootstrap.go:243`), its probe creates
     > and removes only the file `.touch`, and nothing later in `bootstrap` names an entry of it but `db`;
     > the stage proof derives the fact from `TouchDirAll`'s committed bound (`bootSnap.snapDir_carve`).

## Verdict

**Sound** (survives). No counterexample was found.

- The coordinator's `mkdir` program panics in Go but has no triple. It fails three ways: the claim on the
  name is the invariant's alone, at `own 1`, with disjoint claims; the data directory's key is never whole;
  and closing the invariant after a `mkdir` contradicts the fact itself.
- No trusted body (`SaveDBFrom`, `ReleaseSnapDBs`, the `bootstrap` axioms) makes a directory under a claimed
  name, so the fact they keep or produce is true of every real run and crash.
- The conjunct is satisfiable: proved at the first start and at a crash, and kept by the bodies.

Docstring corrections are needed: `SaveDBFrom`'s line numbers, and link rather than rename. Notes are
missing on the four `bootstrap` axioms, and the brief's "NewServer* axioms" are theorems.

Not tried: a Lean counterexample (no attack reached a provable triple); building the commit (not allowed in
the worktree; the review rests on the source text and on `sorry`-free reading of `BootSnapCarve.lean` and
`snapDir_carve`); `backend.defrag`'s `db.tmp.*` file under the claim's names when defragmentation runs
after boot (a file, so outside this fact; whether its spec steps on the claim is the claim #34 question,
not F1's).
