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

## Re-review (2026-12-06): the chunked passes (101c4af339) and the directory-read text (e92fdf5473)

Reviewer: a fresh reviewer who is not an author (`axiom` skill; read-only apart from this section and
its index row). No Lean was run, no Go test was run (configuration C was not used). The raw
measurements of this round are absent: `/shared/tmp/zeldovich-coordinator/issue88w/h52/` holds only
`LOG.md` (no `measure-*.txt`), so the "measured" claims of `TestAtRemoveAllChunks` and
`TestNoIoErrPermDirRead` are unchecked here; the tests were read and their logic is right (below).

Target: `git show 101c4af339 -- models/os/model.go Code/os.lean examples/osfs/semantics/` (the model
of `os.RemoveAll`/`removeAllFrom`), against go1.27.3 `src/os/removeall_at.go` (`removeAll`,
`removeAllFrom`, `openDirAt`), `root_unix.go` (`rootOpenDir`, `removefileat`, `removedirat`) and
`dir_unix.go` (`readdir`'s buffer); and the held text commit `e92fdf5473` (`Impl.lean`'s
"Environment", `Assumptions.lean`'s `NoIoErr` docstring, `env_config.go`, `assumption_no_io_err.go`,
`doc.go`).

### Verdict

**The model change is sound, and F1 is resolved. The held text `e92fdf5473` fixes F2 and C1, but its
argument that the read clause concerns only the boot tree is wrong on this branch (R1).**

- Q1, every run of Go's `removeAllFrom` (on C, under `NoIoErr` with every inode covered): **yes**.
  The model's run for each case is below.
- RemoveAll's exits are **unchanged**. `RemoveAll` itself is untouched by the diff. In
  `modelRemoveAllFrom` the returns are the same, in the same conditions: unlinkat's
  `nil`/`unlinkat` error, openat's `nil`/`unlinkat uErr`/`openfdat` (the last overwrites `rerr`, as
  Go's assignment does), the readdir's `nil` on `ENOENT` or `readdirnames(readdirent)` error after
  closing the fd, and rmdirat's `nil`/`rerr`/`unlinkat`. `rerr` keeps the first recursive error
  across chunks and passes, as Go's `recurseErr`. The one difference: a readdir error can now come
  after a chunk's removals in the same pass. Go has that run too, and the return value is the same.
- F1 (previous review): **resolved** (below).
- **R1 (unsound relative to the stated environment, on this branch; text only).** Details below.
- Caveats R2–R5 (sound; to note or tidy).

### Q1: Go's runs, case by case, in the model

1. **A chunk is a prefix of the read.** Go's `Readdirnames(1024)` returns exactly 1024 names unless
   a `getdents` returns 0 (EOF) or an error (`dir_unix.go`: the loop runs `for n != 0`, and stops at
   1024 without another `getdents`).
   - The model calls `gomodel.Choose()` before every `fsDirReadNext`, EINTR retries included.
   - So the model's chunk can stop at Go's 1024th name (no `done` read), at EOF (the `done` read:
     `end`), or at an error.
   - Go never returns a short chunk that is not at EOF. The model can, which only adds runs.
2. **Names that come from `getdents` buffering.** Go's `getdents` at time T fills an 8 KiB buffer
   (about 340 entries). Its names reach the caller later, and the ones beyond the 1024th are kept
   in `dirInfo` for the next `Readdirnames` on the same fd.
   - Go uses that buffer again only in the inner loop, when all 1024 removals of a full chunk
     failed. Then the next chunk's first names are names read at T, before this thread's failed
     removals and before whatever other threads did meanwhile (removes, renames, creates).
   - In the model, the read begins at the first `DirReadNext` of the pass. That step can be placed
     at Go's first `getdents`, since nothing else of this thread happens between them.
   - `DirReadNext` returns any name in `seen` (present when the read began, or added since; the set
     never shrinks) that is not in `returned`.
   - A name in the buffer from T was present at T, which is no earlier than when the read began, so
     it is in `seen`. It is not in `returned`: it was never returned, or it was touched since (a
     removal, a rename, a re-create), which `note` clears.
   - So a stale buffered name is allowed, even one removed since T. So is a name returned again
     from a later `getdents` after a re-create.
   - The outer loop closes the fd, so the buffer is dropped (`file.Close()`). The model's next pass
     opens a new `idle` fd.
3. **Inner loop** (another chunk on the same fd only when `numErr == 1024`). In the model, after
   any chunk not at its end, `!gomodel.Choose()` decides whether to read another chunk, so the model
   has more runs than Go. After `end` the model leaves the loop, so it never makes the read that
   would be stuck (`OsDirRead.done`). Go never reads past EOF either: a chunk ending at EOF has
   `respSize < 1024`, so `numErr != reqSize`.
   - Go's empty chunk at EOF (a full chunk, then `io.EOF` with no names) is the model's chunk whose
     first read is `done`.
4. **Outer loop** (another pass when `respSize == 1024`). The model makes another pass or not, by
   choice. Any extra stop leaves entries, and then `Rmdirat` gives `ENOTEMPTY` (`PathErrno`) and an
   error: more runs than Go, not fewer.
5. **Concurrent creates, removes and renames by other threads.** Each one is a `metaDo` that
   `note`s every open dfd, so a touched name leaves `untouched` and `returned`, and an added name
   enters `seen`.
   - The model has the F1 run. Pass 1 reads Go's 1024 names in Go's order (any `seen` name may come
     next), removes them (`NoIoErr` forces those removals, as Go's succeed), does not read another
     chunk, and closes the fd. Pass 2 opens a new fd (`idle`, so `untouched` is the present set,
     with `x`) and returns `x` and the old names in Go's hash order.
   - A name another thread renamed into the directory, or out of it, is covered the same way.
6. **`NoIoErr` with every inode covered.** It forces only:
   - errno 0 (or `ENOENT` of a dead directory) on `DirReadNext`. Both the name answer and `done` have
     errno 0, so neither is forced over the other;
   - success of a covered `Unlinkat` of a present file, `Openat` of a present directory, and
     `Rmdirat` of an empty one;
   - `EISDIR`/`ENOTEMPTY` where Linux gives them.

   Go's runs in C's environment have the same outcomes. An absent name (removed by another thread)
   has no success, so any errno, `ENOENT` included, is allowed: Go's `IsNotExist` path. The
   inner-loop case (`numErr == 1024`) under `NoIoErr` needs 1024 failed recursive removals, for
   example of subdirectories that other threads keep filling. The model has those runs.
7. **The translation.** The regenerated `modelRemoveAllFrom.impl` in `Code/os.lean` has the new
   `end` cell, the `Choose` before each read, the `end || !Choose()` exit and the moved
   `fsDirClose`, matching the Go. It was read in the diff, not re-run (`etc/goose.py --check` is
   CI's).

What this rests on and was not re-attacked: `DirReadNext`'s own claims about ext4. The end comes
only once every name that was present when the read began, is present now and was untouched since
has been returned. A name is not returned twice without a touch in between. Both claims are older
than this change, and the change does not add to them.

### F1: resolved

The previous review's run (an `x` created once `f0` is gone, then removed before an old name) is now
a run of the model under `NoIoErr` (item 5). The model no longer depends on failures with no effect:
the "load-bearing" sentence is gone from `model.go`, from `Code/os.lean`'s docstring and from
`meta_at_calls.go`. `TestAtRemoveAllChunks` is the right test:
- it counts the old names still present after `x` is seen gone, so each of them was removed after
  `x`;
- it tolerates `x` being left behind (`f0` in the second, last pass, with `ENOTEMPTY`) and `d` being
  gone first;
- it fails only if no trial in 40 shows the run. At about 1/2 per trial (`f0` in the first chunk),
  a false failure has probability about 2^-40.

Its output on C was not available to check.

**Correction (2026-12-10, #85 7596844369).** The 2^-40 bound was wrong: the trials were not independent.
With the same names in every trial, ext4's hash order (the filesystem's hash seed) decided once per
filesystem whether `f0` fell in the first chunk, so a run saw F1 in all of its trials or in none. On C,
F1 was seen in 2 of 5 fresh-`mkfs` runs (39/40, 40/40; the other three 0/40;
`notes/axiom-review/fs-osmodel-i85/measure-c-run{1,2,3}.txt`). The test now names each trial's files
with its own prefix (`t<tr>.f<i>`, `t<tr>.x`), so the trials are independent: on C, 4 of 4 runs PASS,
with F1 in 17, 20, 19 and 17 of 40 trials (`measure-c-run4-fixed.txt`). F1 stays measured on C.

### R1 (unsound relative to the stated environment on this branch): mkdirs give the owner read only with an umask clause the branch does not have

**What the text says.** `e92fdf5473` adds "read" to the directory permission clause, and says (in
`Impl.lean`'s "Environment", `Assumptions.lean`, `env_config.go` and `assumption_no_io_err.go`) that
this is "a statement about the tree at boot, since the program's own `mkdir`s grant their owner
read, write and search: the models are stuck on a mode that does not".

**Why that is not enough.** The models check the *requested* mode (`mode&0o700 == 0o700`). The
kernel applies the process umask. The branch's own `meta_perm_owner.go` says so: "the clause also
needs the process umask to have none (umask&0o700 == 0)", measured with umask 0o200 in
`TestPermOwnerUmask`. That umask clause (`33ece06905`) was reverted on this line (`deabf5cf90`) and is
held on `i88w-permenv/2026-12-06`, together with the default-ACL clause (G1 of `fs-perm-owner.md`).
Neither is in this branch's environment text, which never mentions the umask.

**Counter-program** (not run, not proved). Run it as a non-root uid with umask 0o400 (owner read
masked; the boot root `dir` is mode 0o700, so it satisfies every stated clause), under
`FsNoErrOn {dir/b, dir}` (every inode covered):

```go
func Main(dir string) {
	b := dir + "/b"
	if os.Mkdir(b, 0o700) != nil { return }      // mode 0o300 on disk
	if os.Mkdir(b+"/s", 0o700) != nil { return } // needs search+write on b: 0o300 has them
	if os.WriteFile(b+"/s/f", nil, 0o600) != nil { return }
	if os.RemoveAll(b) != nil { panic("RemoveAll") }
}
```

- **The model.** `Remove(b)` gives `EISDIR`, then `ENOTEMPTY`. The parent's `open` is forced to
  succeed. `Unlinkat(b)` gives `EISDIR`, and `Openat(b)` is forced to succeed (`IoCovers "Openat"`,
  `ErrnoZero`). Everything below is then removed, so the result is `nil`.
- **Go.** `openat(b, O_RDONLY|O_DIRECTORY)` gives `EACCES` (`may_open` needs read), so `recurseErr`
  is `openfdat`. `removedirat(b)` gives `ENOTEMPTY`, and `RemoveAll` returns `openfdat b: permission
  denied`, so the program panics.

The program meets the clause as the new text explains it: the boot tree is readable, and the program
only makes `mkdir`s the models allow.

**Scope.** The same gap already exists for search and write: under umask 0o200 or 0o100, the second
`Mkdir` or the create gets `EACCES`, while `NoIoErr` forces it on a covered path. `e92fdf5473`
extends it to read, and its sentence is the argument that should close it.

**Fix (not applied).** Either land the held umask clause (`umask & 0o700 = 0`) and G1's
default-ACL clause together with `e92fdf5473` (they are held on `i88w-permenv` for the same
reviewers), and cite them in the sentence. Or drop "a statement about the tree at boot" and state
the clause of every directory of the roots' trees at every step. Until then the sentence is false.

### Caveats (sound; to note or tidy)

- **R2. The fd-limit clause now also bounds tree depth.** "At every `open` and `openat` the process
  holds fewer fds than its `RLIMIT_NOFILE` soft limit" now has to hold inside `RemoveAll`. Go's
  `removeAllFrom` keeps one directory fd open per level of recursion, plus the parent's. A tree
  deeper than the soft limit makes a covered `openat` give `EMFILE`, which `NoIoErr` excludes.
  - `mkdir` alone, with `PathFits`, cannot build a tree deeper than about 2048 levels, below C's
    raised limit.
  - Repeated `rename`s of a directory into a deeper one can build any depth.
  - The clause is "the deployment's" (a premise on the program as much as on the environment). It
    should say that it covers `RemoveAll`'s depth.
- **R3. `model_os_removeall.go`'s new phrase "except under NoIoErr on the path and its parent".** The
  calls below the top level are covered by inode (`S.ino`), not by path. The phrase is right only
  because every `FsNoErrOn`/`FsNoErr` covers every inode. Better: "under `FsNoErrOn` with the path
  and its parent in `Ps`".
- **R4. `doc.go`'s fd-limit row.** `e92fdf5473` inserts "(open and openat)" as a line of its own in
  the left column, between "+ C's fd limits: no EMFILE/ENFILE" and "(assumed; contrast:", which
  splits the right column's "NoIoErr's docstring, Impl.lean's" / "\"Environment\"
  (env_config.go)". Cosmetic.
- **R5. Still open from the previous review.** C3 (`Openat` has no `ENOENT` premise; now stated in
  `meta_at_calls.go`) and C4 (a parent that is a file is stuck) are unchanged, and both are sound.
  `TestNoIoErrPermDirRead` (as nobody: `RemoveAll` of `b` holding a 0o300 `s` gives `EACCES`; with
  0o700 it succeeds) is the right contrast for F2. Its output was not available.

### Not tried

- Lean: the R1 program was neither translated nor proved. The argument rests on `IoCovers "Openat"`
  and `ErrnoZero` with every inode covered, as in F2.
- Go: nothing was run. R1 needs a non-root uid and umask 0o400 on C.
- The older `DirReadNext` claims on ext4 htree under concurrent change (completeness at the end, no
  duplicate without a touch), including a directory that becomes indexed during a read.

### The author's follow-up (helper H52, 2026-12-06)

- R1: the held text now says the boot-tree argument rests on the umask clause held with it on
  `i88w-permenv/2026-12-06` (`3a23e36176`, with the default-ACL sentence `a60a09e532`); the three are
  one packet and land together (`1824e3e71b`, held).
- R2: the fd-limit clause says it bounds the depth of the trees `os.RemoveAll` removes (`1824e3e71b`,
  held).
- R3: `model_os_removeall.go` says "with every inode covered (`FsNoErrOn`)" (`ec3f1e5a1c`).
- R4: the `doc.go` row re-laid (`1824e3e71b`).
- The raw output of the C runs (`TestAtRemoveAllChunks`, `TestNoIoErrPermDirRead`, and H51's
  `TestAtCalls` etc.) is in `notes/axiom-review/fs-r2-pathfits/`.
