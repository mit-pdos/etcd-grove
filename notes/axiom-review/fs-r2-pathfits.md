# Review of #88 R2 in the Linux file extension: `PathFits`, the `*at` calls, `os.RemoveAll` over them, `NoIoErr`'s extension (worktree i88w-r2fs, 07e01d9b29)

Reviewer: a fresh reviewer who is not an author (`axiom` skill; read-only apart from this report and its
index row), 2026-12-06. No Lean was run. No Go test was run: configuration C was out of reach, and the
author's raw measurements (`/shared/tmp/zeldovich-coordinator/issue88w/h51/measure-*.txt`) did not
exist when this review was written. That directory held only `IOCOVERS.md`, `LOG.md` and `build1.txt`.
The claims below are argued from Go 1.27.3's source, from Linux `fs/namei.c` and ext4 semantics, and
from the branch's tests as written.

Target: `git diff origin/lean...HEAD -- GooseLang/Ext/Fs/Impl.lean GooseLang/Ext/Fs/Assumptions.lean
TrustedCode/os.lean models/os/model.go models/os/stubs.go Code/os.toml examples/osfs/semantics/`:
1. `PathFits` moves into `Impl.lean`. With a path that does not fit, `Open` (both cases), `OpenOutside`,
   `Rename` (either path, and the `s = t` no-op), `Mkdir`, `Unlink` and `Rmdir` have no success and no
   effect.
2. Three new steps, `Unlinkat`, `Rmdirat` and `Openat`, act on the entry `b` of `df.ino` for a
   directory fd `df`. They require `NameOk b` and check only `PathFits b`.
3. `os.RemoveAll`'s model (`RemoveAll`, `modelRemoveAllFrom`, three `*Loop` helpers) now runs over
   these steps, with the Go and GooseLang stubs `fsUnlinkat`, `fsRmdirat` and `fsOpenDirAt`.
4. `NoIoErr` gains `IoCovers`, `ErrnoZero` and `PathErrno` cases for the three steps. This commit is
   marked HELD for Upamanyu and Frans.
5. Examples: `meta_path_too_long.go`, `meta_at_calls.go` (with their tests), `model_os_removeall.go`,
   `doc.go` and `assumption_no_io_err.go`.

## Verdict

**Unsound, in item 4: `NoIoErr`'s coverage of the `*at` calls, combined with the `RemoveAll` model.**
**The semantics change survives: items 1, 2, 3 taken alone, and the label of `CallBegin`.**

- **F1 (unsound, argued; the counter-model is written below, but was neither run nor proved).**
  `IoCovers` covers `Unlinkat` on every directory whose inode is covered. `FsNoErrOn`/`FsNoErrIno`
  cover every inode. So in every theorem stated with them, an `unlinkat` of a file anywhere under a
  `RemoveAll` must succeed.

  That removes the "fail with no effect" outcome. The model's own comment calls this outcome
  *load-bearing*: it is how the model, which reads the whole directory per pass, reproduces Go's
  removal in 1024-name chunks with a reopen between chunks.

  Without that outcome, one ordering is lost. Go can remove a name created concurrently (after the
  first chunk) before an old name of the second chunk. The model under `NoIoErr` cannot.
- **F2 (unsound with respect to the stated environment; the gap is pre-existing for `Open`, and the
  branch makes it reach every directory).** `openat(O_RDONLY|O_DIRECTORY)` needs **read** permission
  on the directory it opens (`may_open`). The environment grants only "search and write" on
  directories. With every inode covered, `NoIoErr` forces every `Openat` of a subdirectory to succeed.
  A boot-tree directory of mode `0300`, opened by a process that is not root, gives `EACCES` in Linux,
  and Go's `RemoveAll` then returns an error. The model proves it returns `nil`.

The caveats C1–C5 below are sound but worth stating. Every attack on items 1–3 alone failed (A1–A14).

## The claims, in plain words

- **`PathFits p`** holds when `|p| < 4096` and every 256-byte infix of `p` contains a `/`. For a name
  (no `/`), this means at most 255 bytes.
- **A path call on a path that does not fit** fails with any nonzero errno and changes nothing; the
  call still ends (`metaEnd`).
- **`Unlinkat(tok, fd, b)`**: `NameOk b`, `fd` one of `dfds`, and `tok` names a call in flight whose
  path is not read. It can remove the file entry `b` of `df.ino` only when `PathFits b`. It fails with
  any errno, with or without that effect, and with no effect in every other case. **`Rmdirat`** is the
  same for an empty directory.
- **`Openat(fd, b)`**: `NameOk b` and `fd` one of `dfds`. It gives a fresh idle dfd on the directory
  `b` names, only when `PathFits b`, or it fails with any errno and no change. It has no `ENOENT`
  constraint and takes no call token.
- **`NoIoErr`** covers the three on an fd of a covered inode (`S.ino st df.ino`) with `PathFits b`:
  - a success, when one exists, is required (`ErrnoZero`: `Val 0`, or `osRes _ 0` for `Openat`);
  - `unlinkat(b, 0)` of a directory must give `EISDIR`;
  - `unlinkat(b, AT_REMOVEDIR)` of a non-empty directory must give `ENOTEMPTY`.

## Attacks on the semantics (items 1–3)

| # | Attack | Linux on C (argued) | Model | Result |
|---|---|---|---|---|
| A1 | A path of 4095 bytes, then 4096 | `getname` copies at most `PATH_MAX` with the NUL. 4095 bytes pass; 4096 or more give `ENAMETOOLONG` before any walk | `p.length < 4096` | exact |
| A2 | A 255-byte and a 256-byte component, anywhere in the path | `ext4_lookup` rejects more than `EXT4_NAME_LEN` (255) with `ENAMETOOLONG`, before any change. Such a name is never in the dcache, so the RCU walk cannot bypass the check. An earlier missing or non-directory component gives `ENOENT`/`ENOTDIR` first | no success, no effect, any errno | contained |
| A3 | A Linux success or effect on a path that does not fit (`O_CREAT`, `O_TRUNC`, `rename` with only `t` too long, `rename(s, s)`, `mkdir`) | none: every modelled call looks up its last component (`lookup_open`, `lookup_one_qstr_excl`) before acting, and both rename paths are looked up before `vfs_rename` | no success and no effect in each step; the failure disjuncts with the effect are guarded too | contained; the author's `TestPathTooLong` covers each |
| A4 | `LstatDir` (unchanged) on a directory path that does not fit | `lstat` fails, so `os.Rename` proceeds to `rename(2)`, which fails with `ENAMETOOLONG` | may answer `isDir = 1` (Go then returns its `EEXIST`-style error), or `0` (then `Rename` fails) | the model is a superset (an extra error outcome). Sound |
| A5 | `unlinkat`/`openat` by name where the directory's full path is 4096 bytes or more | succeeds. `filename_parentat` starts from the fd's `f_path`, and `getname` sees only the name | `PathFits b` only | contained (the author's `TestAtCalls`) |
| A6 | `*at` on an fd of a directory that was renamed (including by another thread, while the call is in flight) | the fd pins the inode; the lookup and the change run under the directory's `i_rwsem`; a cross-directory rename takes both parents' locks, so the call is atomic with respect to any rename | acts on `df.ino`, one atomic step | contained. No walk, so the label not making renames wait is harmless |
| A7 | `*at` on an fd of a removed (dead) directory | `IS_DEADDIR` gives `ENOENT` from the lookup | a removed directory has no entries (`TreeWf`; `Rmdir`/`Rmdirat` remove only empty directories; rename replaces only empty ones), so there is no success | contained |
| A8 | `b` = `.`, `..`, empty, containing `/` or NUL | `EINVAL`/`ENOTEMPTY`/`EBUSY`, or `..` escapes above the tree | stuck (`NameOk`) | conservative |
| A9 | `*at` on an fd above the roots (`ofds`) or on a file fd | Go would act; on a file fd, Linux gives `ENOTDIR` | stuck (`dfds` only) | conservative |
| A10 | The label of `CallBegin` (any string, possibly in another root) | | it puts `(start, p)` in `calls`; `Rename`'s stuck clause reads it, and nothing else does (`Open`, `Unlink`, `Rmdir`, `Mkdir`, `Rename` and `LstatDir` match their own token's path, and the `*at` steps ignore it) | it only adds stuck states. Sound |
| A11 | `start` for the journal order | `start` is the log length at `CallBegin`, taken before the attempt enters the kernel, so it is at most the true value | `Follows` gains fewer edges, so a crash may keep more sets | sound (a superset of the crashes) |
| A12 | `Openat` failing with `ENOENT` on an existing directory | impossible in Linux (it gives `ENOENT` only for no entry or a dead directory) | allowed | a superset. It weakens what `RemoveAll`'s `nil` means without `NoIoErr` (C3) |
| A13 | The `RemoveAll` model against Go's `removeAll`/`removeAllFrom` in turn: `""`, `endsWithDot`, `Remove`'s errno choice (`ENOTDIR` from `rmdir`), `IsNotExist`, the parent's `open` and its errors, `unlinkat`'s `EISDIR`/`EPERM`/`EACCES`, `openDirAt`'s `ENOENT`/`ENOTDIR`/other, the error prefixes, `EINTR` retries (one `CallBegin` per attempt; `ReadDirent`'s `EINTR` loop), the final `removedirat`, the order of `recurseErr` | | it matches Go, with these differences: (i) a parent that is a file is stuck (Go: `unlinkat` gives `ENOTDIR`, an error); (ii) `rootOpenDir`'s `ENOTSUP`/`EOPNOTSUPP`→`ENOTDIR` translation is absent (the model has an extra `openfdat` outcome and has Go's through errno 20); (iii) `checkSymlink` is dropped (no symlinks: environment); (iv) one pass reads the whole directory (F1) | (i)–(iii) conservative or a superset. (iv) is sound without `NoIoErr` and unsound with it (F1) |
| A14 | The `fsWithCall` guard | | it still holds a `CallBegin` of `path` for the whole call. With the `*at` calls following inodes it is no longer needed, but it only adds stuck states | sound |

## F1 (unsound): `NoIoErr` removes the outcome that lets the model simulate Go's chunked passes

**The mechanism.**

- **Go.** Each pass of `removeAllFrom` reads at most 1024 names (`Readdirnames(1024)`), removes them,
  closes the directory and reopens it (`removeall_at.go:84-153`).
- **The model.** Each pass reads the directory **to its end** (`DirReadNext` until `done`, whose
  premise requires every untouched name present to have been returned), and only then removes each
  name read.
- **How the model covered Go's runs.** `models/os/model.go` says so in its own words: "the model's
  first pass may read every name and remove only Go's first chunk … for a reason that is
  load-bearing: the extension's `Unlinkat` and `Rmdirat` may fail with any errno and no effect,
  `ENOENT` included … A tightening of the extension's failure branches … would make this model
  unsound."
- **What `NoIoErr` does to that.** It is such a tightening wherever a covered step has a success:
  `IoCovers "Unlinkat"` holds on `S.ino st df.ino`, and `FsNoErrOn` requires `∀ st i, Sio.ino st i`
  (`FsNoErr.lean:38`). The author's `IOCOVERS.md` notes this: "under it the new calls are covered on
  every directory".
- **Why this branch makes it reachable.** Before the branch, the model removed sub-entries with the
  path `Unlink`, which `NoIoErr` covered only through `S.path`. For a theorem whose `Ps` named only
  `d` and `d/b`, the sub-entries were not covered and the simulation held.

**The run Go has and the model under `NoIoErr` lacks.** Take a directory `D` with N = 2000 files. One
thread runs `RemoveAll(D)`. An observer waits until `D/f0` is gone, then creates `D/x`.

- **In Go,** with probability about 1/2, `f0` is in the first chunk (htree hash order). Then `x` is
  created during pass 1, pass 2's fresh read returns `x` among about 976 old names in hash order, and
  `x` is almost surely removed before at least one old name `z`.
- **In the model under `NoIoErr`:**
  - `f0`'s removal means pass 1's read is finished.
  - That read returned every old name (all untouched, all present).
  - Each removal of an old file is a covered `Unlinkat` with a success, so it gives errno 0 with its
    effect.
  - `x`, created after the read finished, can be removed only in a later pass, so after every old
    name.

**The counter-model.** It is not run and not proved. Shape: `examples/axiomcx/<slug>/`, a closed
theorem under `FsNoErrIno`:

```go
func Main(dir string) {
	d := dir + "/d"
	if os.Mkdir(d, 0o700) != nil { return }
	const n = 2000
	for i := 0; i < n; i++ {
		f, err := os.OpenFile(d+"/f"+strconv.Itoa(i), os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
		if err != nil { return }
		f.Close()
	}
	done := make(chan struct{})
	go func() { os.RemoveAll(d); close(done) }()
	for { // wait for f0 to go
		f, err := os.Open(d + "/f0")
		if err == nil { f.Close(); continue }
		if !os.IsNotExist(err) { return }
		break
	}
	f, err := os.OpenFile(d+"/x", os.O_RDWR|os.O_CREATE|os.O_EXCL, 0o600)
	if err != nil { return }
	f.Close()
	for { // wait for x to go (or RemoveAll to end with it there)
		f, err := os.Open(d + "/x")
		if err == nil { f.Close(); select { case <-done: return; default: continue } }
		if !os.IsNotExist(err) { return }
		break
	}
	for i := 0; i < n; i++ {
		if f, err := os.Open(d + "/f" + strconv.Itoa(i)); err == nil {
			f.Close()
			panic("x removed before an old entry")
		}
	}
}
```

**Why the proof would go through.** Every check uses `Open` without `O_CREAT`. Its `ENOENT` implies
`lookup = none` (the `Open` step itself, with or without `NoIoErr`), and its success implies the path
resolves. Nothing else needs `NoIoErr` beyond `Unlinkat` (forced success in pass 1) and `DirReadNext`
(no early error).

**Expected in Go on C:** a panic in about half the runs, when `f0` falls in the first chunk. (On a
filesystem whose `readdir` returns new names last, such as tmpfs' offset maps, it would not fire.)

**Proposed fix (not applied).** Make the model's pass read **any prefix** of the directory: a
`gomodel.Choose()` that ends the read loop early, before `done`. A pass then removes what it read,
closes, and either makes another pass or stops, as Go does. The comment's "load-bearing" sentence then
goes, and the simulation no longer depends on failures without effect.
`os.RemoveAll.specSubS`'s `nil`-exits argument is unaffected: the exits are unchanged. Until it is
fixed, `NoIoErr` should not be presented as excluding only failures of the environment.

## F2 (unsound with respect to the stated environment): directories are not assumed readable

- **What Linux requires.** `openat(fd, b, O_RDONLY|O_DIRECTORY|O_NOFOLLOW|O_CLOEXEC)` checks
  `inode_permission(b, MAY_OPEN|MAY_READ)` (`may_open`). A process that is not root fails it with
  `EACCES` on a directory of mode `0300`.
- **What the environment grants.** The permissions clause (`Impl.lean:45-47`, `env_config.go:57`,
  `Assumptions.lean:229`) gives "search and write every directory of the roots' trees", and read only
  to files. A boot-tree directory of mode `0300` satisfies it.
- **What `NoIoErr` asks.** `IoCovers "Openat"` covers the parent's inode, which with `FsNoErrIno` is
  every inode, and the step has a success. So `ErrnoZero` forces the `openat` to succeed.

**Counter-model** (not run or proved). Boot tree `d/b/s/f` with `s` of mode `0300`, run as a
non-root uid. The program is `if os.RemoveAll(d+"/b") != nil { panic("x") }`, under
`FsNoErrOn {d, d/b}`:

- **The model.** `Remove` gives `EISDIR` then `ENOTEMPTY` (`PathErrno`). The parent's `open`
  succeeds. `Unlinkat(b)` gives `EISDIR`, and `Openat(b)` succeeds. Inside, `Unlinkat(s)` gives
  `EISDIR`, `Openat(s)` is forced to succeed, and every removal succeeds, so the result is `nil`.
- **Go.** `openDirAt(s)` gives `EACCES`, so `recurseErr` is `openfdat`. `removedirat(s)` gives
  `ENOTEMPTY`, so `RemoveAll` returns that error.

**Pre-existing part.** `IoCovers "Open"` of a covered directory path (`O_RDONLY`) has the same gap
since 2026-11-19. The branch makes it reach every directory by inode.

**Fix.** Add "read" for directories to the environment ("search, read and write every directory of
the roots' trees"), in all three places. This is a statement about C's environment; the process
creating every directory with mode `0o700` or more is the companion that the `perm` finding of
`fs-open-excl.md` (caveat 2) already covers.

## Caveats (sound; to note or tidy)

- **C1. The fd-limit clause names `open(2)` only.** The environment's "Fds within the limits" says "at
  every `open(2)`". `NoIoErr` now also forces `openat` to succeed, so the clause should say
  `open`/`openat`.
- **C2. `PathErrno` for the `*at` calls has no `ENOENT` case.** A covered `unlinkat` of an absent name
  may fail with any errno. That is sound. `RemoveAll` takes `ENOENT` for success, and does so here
  only when the name is truly absent or when `NoIoErr` does not apply.
- **C3. `Openat` has no `ENOENT → no entry` premise.** `Open` has one. Without `NoIoErr`, a
  `RemoveAll` can therefore return `nil` with its target still present (a spurious `ENOENT` from
  `openat`). That is a superset, and the example `model_os_removeall.go` says so ("may return nil
  having removed nothing"). Adding the premise (Linux: `ENOENT` only for no entry or a dead
  directory) would match `Open` and is true on C, but it is not needed for soundness.
- **C4. A file parent is now stuck.** Before the branch, `RemoveAll` with a parent that is a file
  returned Go's `ENOTDIR` error (`modelCloseFd`). It is now stuck (`fsFdKind != 1`). This is
  conservative, but a proof must now rule it out (the specs take `d` a directory).
- **C5. The examples.**
  - `meta_at_calls.go` states the decision, the Lean names, what is allowed and excluded, and the
    evidence correctly. It should add that `Openat` has no `ENOENT` constraint (C3), and, for the
    `NoIoErr` paragraph, the read permission (F2).
  - `model_os_removeall.go` and the comment on `modelRemoveAllFrom` claim the model covers Go's
    chunking. That holds only without `NoIoErr` (F1).
  - The measured claims could not be checked against raw output: no `measure-*.txt` existed.

## Not tried

- Lean: neither counter-model was translated or proved. Both rest on reading `IsFsStep` and
  `NoIoErr`. The F1 argument uses the `done` premise of `DirReadNext`, `OsDirRead.cur` (`idle` starts
  `u = present`), and the read/remove split of `modelRemoveAllFrom`.
- Go: neither program was run. F1 needs ext4's hash order (C), and F2 needs a non-root uid.
- Crashes in the middle of a `RemoveAll` over the `*at` calls: the log entries are the same
  `.remove j b n` as before, with `j = df.ino`.
