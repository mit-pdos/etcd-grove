# Review of `O_EXCL` in the Linux file extension's `Open` (worktree i88w-oexcl, dd066e3bb8)

Reviewer: a fresh reviewer who is not an author (`axiom` skill, read-only apart from this report and
`fs-open-excl/`), 2026-12-06.

Target: the change to the trusted semantics `GooseLang/Ext/Fs/Impl.lean` (diff
`git diff origin/lean...HEAD -- GooseLang/Ext/Fs/Impl.lean`):
- `O_EXCL := 0x80`;
- `OpenExclOk fl`: an access mode other than 3, plus exactly `O_CREAT|O_EXCL`, with or without `O_CLOEXEC`;
- `IsFsStep "Open"`: the flags must satisfy `OpenFlagsOk ∨ OpenExclOk`, and the success disjunct has the
  new premise `excl = true → st0.lookup p = none`.

Also read: `OpenEffect`, `OsState.lookup`/`walk`/`TreePath`/`parent`/`metaEnd`, `OpenOutside`, the header's
environment, `IoCovers`/`ErrnoZero`/`PathErrno`/`NoIoErr`/`MapLockCovers`/`MapLockOk`
(`GooseLang/Ext/Fs/Assumptions.lean`), the `os` model (`models/os/model.go`: `OpenFile`, `Remove`'s loops),
Go 1.27.3's `os/file_unix.go` (`openFileNolog`, `Remove`), the Go example
`examples/osfs/semantics/meta_open_excl.go` and its test, and the author's measurement
(`/shared/tmp/zeldovich-coordinator/issue88w/h43/measure-openexcl-go1.27.3.txt`).

**Verdict: SOUND for the stock-ext4 configuration, with caveats (survives). No counterexample program was found.**
None of the caveats below is specific to `O_EXCL`.

## The claim, in plain words

With `O_CREAT|O_EXCL` (any access mode, with or without `O_CLOEXEC`) on a path `p` of the roots' trees:
- **Success.** Only if `p` does not resolve at the step and its parent is a directory
  (`OpenEffect`'s `none` case). The success creates a fresh empty inode, logs its `create`, and opens a
  fresh fd with the access mode asked for.
- **Failure.** Any nonzero errno, but `ENOENT` only if `p` does not resolve. The state after the step is
  either `st0`, or `st0` plus the effect `OpenEffect` gives:
  - a file at `p`: that effect is `st0` itself, since there is no `O_TRUNC`;
  - a directory at `p`: there is no effect, since `OpenEffect` with `creat = true` on a directory is
    `False`;
  - an absent name: the create, so a failed call may leave the file behind.
- **Stuck.** `O_EXCL` without `O_CREAT`, `O_EXCL` with `O_TRUNC`, every other flag, and `O_EXCL` on a
  path above a root (`OpenOutside` takes only `O_RDONLY` and `O_RDONLY|O_CLOEXEC`).

When `OpenFlagsOk` holds, bit `0x80` is clear (no element of its list has it), so `excl = false` and the
behaviour without `O_EXCL` is unchanged.

## Attacks tried

| # | Attack | Linux/ext4 on the stock-ext4 configuration | Model | Result |
|---|---|---|---|---|
| A1 | `O_CREAT\|O_EXCL` onto an existing file | `EEXIST`, nothing changed (author: inode, size, bytes) | success excluded by `lookup p = some`; failure with `st' = st0` (and `OpenEffect` of a file without trunc is `st0`) | contained |
| A2 | onto an empty or a non-empty directory | `EEXIST` (author) | success excluded; `OpenEffect` with `creat` on a dir is `False`, so `st' = st0` | contained |
| A3 | onto a symlink (to a file, to a dir, dangling) | `EEXIST`, target not created (author) | **not modelled**: the environment says every entry in the roots' trees is a regular file or directory, and the extension has no symlink- or link-making operation (ops: CallBegin, Close, ..., Unlink; no `Symlink`/`Link`), so the program cannot make one either | excluded by environment; the measured outcome is consistent with the model's EEXIST-type failure anyway |
| A4 | absent name, every access mode × `O_CLOEXEC` (raw `open(2)`, 6 combinations) | created, `F_GETFL` access mode as asked; second call `EEXIST`, same inode (this review: `TestAccessModes`) | success: fd `OsFd.mk i (acc≠WRONLY) (acc≠RDONLY)` on a fresh inode | contained. Through `os.OpenFile` only the `O_CLOEXEC` half is reachable (`flag\|modelOpenFlags`) |
| A5 | parent does not resolve (absent, or a file) | `ENOENT` / `ENOTDIR`, nothing created (this review: `TestParentMissing`) | `lookup p = none`, `parent = none`: no success; any errno, `ENOENT` allowed | contained |
| A6 | concurrent create race (2 racers × 2000 by the author; 8 racers × 500 here) | exactly one success per round | one atomic step at `st0`: the second step sees `lookup = some` and must fail | contained. Linux does the lookup and create of the last component under the parent's `i_rwsem` (`open_last_lookups`/`lookup_open`), which is atomic |
| A7 | create racing `rename(src, p)` and `unlink(p)` (2000 rounds each) | outcomes are always those of some order of the two calls: create-then-rename leaves the created inode with nlink 0 and `p` = src; rename-then-create gives `EEXIST`; with a pre-existing `p`, create succeeds only once the unlink has succeeded (this review: `TestRaceRenameUnlink`: 29/1971, 1998/2), never otherwise | both steps atomic; any interleaving | contained (renames and unlinks of a file in the same directory serialize on the directory lock) |
| A8 | `EINTR` | none in 20000 raw opens under a `SIGUSR1` storm (`TestSignalsNoEintr`); Go retries `EINTR` anyway (`ignoringEINTR`) | failure may be `EINTR` with the create done; the `os` model retries, and the retry then fails (`excl`) | the model is **more permissive** than Linux: `OpenFile` can return an error with the file created. Sound; `specCreateExclS` documents it (`o` may be `some` on error) |
| A9 | `ENOSPC`/`EDQUOT`/`EIO`/`ENOMEM`, or failure after the inode is created (`may_open`/`vfs_open`/LSM `file_open` after `FMODE_CREATED`) | possible on a real system (no inode, full directory without `large_dir`, ...) | failure with any errno, with or without the create | contained (a superset) |
| A10 | `ENOENT` when the name exists | impossible: the existence check is under the directory lock | `e = ENOENT → st0.lookup p = none` | consistent with Linux |
| A11 | Linux success where the model has none (the name exists but Linux creates or opens it) | none found. `do_open` returns `-EEXIST` when `O_EXCL` is set and the call did not create the file; `build_open_flags` adds `O_NOFOLLOW` semantics for the trailing component; ext4 without casefold compares names bytewise (the stock-ext4 configuration excludes casefold) | | none |
| A12 | the step placement (path walked one component at a time) | | unchanged from `O_CREAT`: a directory rename is stuck while another path call in the root is in flight | contained (no new risk) |
| A13 | `O_EXCL` without `O_CREAT` | ignored for regular files and directories (author: opens an existing file, `ENOENT` on an absent name) | stuck | conservative: no proof can cover it. `grep`: no axiom or trusted spec in `Spec/`/`Proof/`/`GooseLang/` names `O_EXCL` other than the two proved specs, which require `OpenExclOk`. `etc/tcb-baseline.txt` is unchanged by the branch |
| A14 | `O_CREAT\|O_EXCL\|O_TRUNC` | `EEXIST`, no truncation (author) | stuck | conservative, and rightly left out: had it been admitted, the failure disjunct's `OpenEffect` with `trunc` would allow a truncation, which is still sound (more behaviours) but would need the `BusyAt` premise to be re-examined |
| A15 | `NoIoErr` (`IoCovers "Open"`: any flags on a covered path that fits) | | the "success exists" condition (`succ`) is computed from `IsFsStep`, including the `excl` premise. So on an existing name `succ` is false, and `PathErrno "Open"` constrains only calls without `O_CREAT`: **nothing is asked**, and no real `EEXIST` is excluded. On an absent name whose parent is a directory and with a free fd, `succ` holds and errno 0 is required. The real failures there (`ENOSPC`/`EDQUOT`/`EIO`/`ENOMEM`/`EINTR`) are the ones `NoIoErr` already assumes away for `O_CREAT` ("the filesystem has room for these files", no signals) | no new real outcome is excluded |
| A16 | `NoMapLockErr` with no free fd | | `EINTR` with the failure's effect (possibly the create), then a retry that fails | consistent with the spec's documented "`some` on error"; the state needs 2^63 open fds |

## Counterexample attempts

The program shapes tried, none of which works:
- **Check the outcome of `OpenFile(O_CREATE|O_EXCL)` on an existing file.**
  `if f, err := OpenFile(p, O_RDWR|O_CREATE|O_EXCL, 0o600); err == nil { panic(...) }`, with `p` a file
  or directory created earlier. The model gives no success there, and neither does Linux.
- **Two goroutines create the same name.** Panic if both succeed. The model's atomic step lets at most
  one succeed, and so does Linux (A6).
- **Rely on an error meaning nothing was created.**
  `if err != nil { if _, e := os.Stat(p); e == nil { panic } }`. This is not provable from the model,
  since the failure disjunct allows the create (and `specCreateExclS` says so). So this program does
  not refute the semantics in that direction.
- **Use a symlink.** A program cannot create one in the model: there is no operation for it, and
  `os.Symlink` is not modelled. The environment excludes pre-existing symlinks, so a symlink program
  cannot have a proof.

## Caveats (not specific to `O_EXCL`; already true for `O_CREAT`)

1. **Symlinks are not modelled at all.** `lookup` walks only `.file`/`.dir` entries, and the
   environment forbids other entry kinds in the roots' trees. Linux's `O_EXCL` behaviour on a symlink
   (`EEXIST` whatever the target) is therefore outside the model, not contradicted by it.
2. **`perm` is ignored**, and the permission environment ("the process may read and write every file in
   them") is one the program itself can falsify. Example: a non-root process creates a file with
   `O_CREAT|O_EXCL` and `perm = 0`; Linux still opens that call's fd. A later `open(O_RDWR)` of the file
   then gets `EACCES`, which `NoIoErr` excludes. The semantics alone allows any errno, so this is not
   unsound. But a theorem under `NoIoErr` says nothing of such a run. Every measurement here ran as
   root (`CAP_DAC_OVERRIDE`), so this was not measured.
3. **Errors are not pinned.** The model never pins `EEXIST`, so no proof can show that
   `os.IsExist(err)` holds. That is conservative.

## The proved specs resting on it

**`Spec/os/OpenFileExclS.lean` (`os.OpenFile.specCreateExclS`/`Snc`).** The precondition
`OpenExclOk (flag ||| 0x80000)` forces the flags the semantics admits, and `osPathS R d dq j` makes the
parent a directory. The postcondition says:
- the name held something ⇒ outcome `none` and `err ≠ nil` (Linux: `EEXIST`, nothing changed; measured);
- success ⇒ outcome `some (x, s, i)` with a fresh fd on a new inode, at offset 0, with the access mode
  of `flag` (Linux; A4);
- otherwise an error with outcome `none` or `some`, documented as "a non-nil error does not mean nothing
  was created" (a superset of Linux; A8/A9).

The statement matches Linux on the stock-ext4 configuration. It is weaker than Linux in two places: the errno is not pinned, and an
error does not rule out a create. Both weaknesses are deliberate and documented. No pure fact in it is
false on the stock-ext4 configuration.

**`Spec/os/RemoveAbsentS.lean` (`os.Remove.specAbsentS`).** Go's `Remove` calls `unlink` and then
`rmdir`, each retried on `EINTR`, and returns an error when both fail (go1.27.3 `os/file_unix.go:357-387`;
the model matches). On an absent name both fail with no effect: Linux gives `ENOENT` (measured,
`TestRemoveAbsentOrDir`), and the model gives any errno with no change. The postcondition says only
`err ≠ nil` and that the claim is unchanged: true on the stock-ext4 configuration. The premise `N.Mem b`, with the claim keeping `b`
absent, excludes a concurrent create, which is what makes "both fail" true.

## Not tried

- A crash during or just after an `O_EXCL` create. It goes through the same `create` log entry as
  `O_CREAT`, which earlier reviews covered.
- A non-root run for caveat 2.
- Kernel fault injection (`ENOSPC` by exhausting inodes). The model already allows every such failure.
- A Lean counterexample proof: there was no Go panic to make one for.

## Evidence files

- `notes/axiom-review/fs-open-excl/oexcl_review_test.go`, `go.mod`, `run.sh`: run on the VM with
  `VM_CMD='export GOTOOLCHAIN=go1.27.3; notes/axiom-review/fs-open-excl/run.sh -v' /shared/tmp/vm-build.sh`,
  on the stock-ext4 configuration via `fs-config/mkfs-mount.sh` and `check.sh`. 5 tests, all PASS.
- `notes/axiom-review/fs-open-excl/output-go1.27.3.txt`: the output, including `check.sh`'s
  confirmation of the stock-ext4 configuration (kernel 7.0.0-1018-gcp).

This reviewer was asked not to edit `notes/axiom-review/README.md`, so its index row
("fs-open-excl (no report yet) ... review pending") still needs updating to point here, with the
verdict **survives**.


## Lead's note on caveat 2 (2026-12-06)

The stock-ext4 configuration does not say the process runs as root (`notes/axiom-review/fs-config/README.md`, `env_config.go`'s permissions clause state the permissions as a property of the environment, not a uid). So caveat 2 is a finding on the existing model, recorded in `notes/audit.md` ("The file model ignores `perm`"); coordinator-E decided its fix on #88 (7460073313: the os model stuck on a create below `0o600`, a mkdir below `0o700`; 7460198442: the stock-ext4 configuration's environment states `umask & 0o700 = 0`), on its own branch.
