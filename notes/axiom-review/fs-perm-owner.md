# Review: the trusted os model's owner-permission stuck points (etcd-grove#88)

Reviewer H48 (not the author: H45 wrote the change). Skill `axiom`. 2026-12-06. Reading, Go
measurements on the stock-ext4 configuration, no Lean run. Read only: no repository file edited.

## What was reviewed

Branch `i88w-perm/2026-12-06` (worktree `/shared/etcd-grove-wt/i88w-perm`):

- `aa9d4f3a00`: `models/os/model.go`'s `modelCreatePerm` (called first by `OpenFile`: stuck when
  `flag&O_CREATE != 0 && perm&0o600 != 0o600`, whether or not the name exists) and
  `models/syscall/model.go`'s `Mkdir` (below a root, `fsPathKind == 1`: stuck when `mode&0o700 != 0o700`);
  `Code/os.lean`, `Code/syscall/chunk0.lean` regenerated; `Proof/os/CreatePerm.lean`
  (`os.CreatePermOk`, `os.wp_modelCreatePerm`, proved); the specs' new premises
  `perm &&& W32 0o600 = W32 0o600` / `perm &&& W32 0o700 = W32 0o700`; the docstrings of
  `GooseLang/Ext/Fs/Assumptions.lean` (`NoIoErr`'s permissions clause) and `env_config.go`;
  the example `examples/osfs/semantics/meta_perm_owner.go` and its `_test.go`.
- The semantic part of the merge `ff27258b29` (`Spec/os`, `Proof/os`): lean's new
  `os.OpenFile.specCreateExclS/Snc` take the same perm premise, and their proofs start with
  `wp_create_perm (os.CreatePermOk_of_perm _ hpm)`. Consistent with the rest.
- In passing, `33ece06905` (the stock-ext4 configuration: the process umask has no owner bits; held for
  review), since the docstring claim reviewed here depends on it.

## Verdict

**Survives, with one gap in the docstring's claim** (not in the model).

- The model change is sound: it only adds stuck points (`gomodel.Stuck` is `Panic "not modelled"`,
  which no WP rule steps), so the model's behaviours stay a subset of Go's.
- It closes the gap for every path translated code has to make a file or directory: the extension's
  `Open` with `O_CREAT` is reached only through `os.OpenFile` (behind `modelCreatePerm`), and the
  extension's `Mkdir` only through `syscall.Mkdir` (behind the new check). No translated code can
  change a mode, an owner, a uid or the umask.
- **Gap G1 (environment, analogous to the umask):** a default POSIX ACL on a covered directory
  overrides both the umask and the owner bits the models require. Measured on the stock-ext4 configuration as nobody: under a
  parent with default ACL `user::r-x`, a create with perm 0o600 makes a 0o400 file (reopen O_RDWR:
  `EACCES`), `Mkdir(0o700)` makes a 0o500 directory (create in it: `EACCES`), and `MkdirAll(…/a/b/c,
  0o700)` itself fails with `EACCES`. The stock-ext4 configuration mounts ext4 with `acl` (the default, `check.sh` shows it), and
  neither the stock-ext4 configuration nor `NoIoErr` excludes default ACLs. So "the program's own calls cannot undo" the owner's
  access is false in such an environment. The clause still holds as a premise there would be false, so
  every theorem would be vacuous for that run: the same situation the umask clause of `33ece06905`
  fixes for the umask. Proposed fix below.
- Not too strong for any verified program (question 3). It is stricter than Go in one case nobody uses
  (an `O_CREATE` open of an existing file with an owner-less perm, which Go performs without changing
  the mode).
- The example measures every claim it makes on the stock-ext4 configuration as a non-root user. The `0o750` directories
  (`walfs`'s `dirswap.go`), `0o640`, `MkdirAll`'s intermediate directories and the group/other bits
  are measured below, not in the example.

## Q1: is the model sound?

- `Stuck.impl = λ: <>, Panic "not modelled"` (Perennial `TrustedCode/internal/gomodel.lean`), which no
  WP rule steps and `recover` cannot catch. A verified program never reaches it, so no proof can rely on
  anything after it. Adding it removes behaviours and never adds one.
- `modelCreatePerm` runs before the `EINTR` loop and before any extension step, and reads only its
  arguments. `Mkdir`'s check runs after `fsPathKind` (a pure read, `st' = st`) and before `fsMkdir`.
  Neither changes state before getting stuck.
- The translation matches the Go: `Code/syscall/chunk0.lean` `Mkdir.impl` tests
  `mode & W32 448 ≠ W32 448` → `gomodel.Stuck`, and `Code/os.lean`'s `OpenFile.impl` calls
  `modelCreatePerm` first.
- `os.CreatePermOk flag perm := (flag ||| 0x80000).toNat / O_CREAT % 2 = 1 → perm &&& 0o600 = 0o600`.
  The `O_CLOEXEC` bit does not touch bit 6 (`O_CREAT`), so this is Go's `flag&O_CREATE != 0`.
  `wp_modelCreatePerm` is a theorem, and `etc/tcb-baseline.txt` is unchanged by the branch.
- `os.Mkdir` passes `syscallMode(perm)`, whose low 9 bits are `perm`'s, so the spec premise on `perm`
  is the model's test on `mode`.

## Q2: does it close the gap? Attacks tried

| # | Attack | Outcome |
|---|---|---|
| A1 | `os.Chmod`, `(*File).Chmod`, `syscall.Chmod/Fchmod/Fchmodat`, `unix.Fchmod*` | Blocked. None has an `.impl` anywhere (main tree, every part, `TrustedCode`, Perennial). They are names only, and no axiom gives one a spec (`grep` of `Spec`/`Proof`/parts). |
| A2 | Owner change: `Chown`, `Lchown`, `Fchown`, `Root.Chown` | Blocked: names only. A non-root process could not give a file away anyway. |
| A3 | `setuid`/`setfsuid`/`setreuid`/`setresuid` | Blocked: names only. |
| A4 | `Umask` | Blocked: names only (`33ece06905`'s claim, rechecked). |
| A5 | `setxattr` (writing an access or default ACL) | Blocked: names only. |
| A6 | `O_CREATE` on an existing file | Covered, more strictly than needed: stuck whatever the name holds. A perm on an existing file never changes its mode (measured D: perm 0 on an existing 0o640 file, mode stays 0o640, reopen works). |
| A7 | `os.Create` (`0o666`) | Not translated with a body (no `Create.impl` in `Code/os.lean`). Its callers (bbolt `common.CopyFile`, gryff, quepaxa) therefore have no proof through it. Its Go body is `OpenFile(…, 0o666)`, which the check passes anyway. |
| A8 | `CreateTemp` (`0o600`), `MkdirTemp` (`0o700`) | Names only, and their Go perms pass anyway. |
| A9 | `MkdirAll`'s intermediate directories | Covered. Go's `MkdirAll` passes the same `perm` to every level, through `os.Mkdir` → `syscall.Mkdir` (translated with bodies). Measured: `MkdirAll(…/a/b/c, 0o750)` gives 0o750, 0o750, 0o750. |
| A10 | Other routes to the extension's `Open`/`Mkdir` | None. `fsOpen` has three callers in `Code/os.lean`: `OpenFile` (checked), plus `modelStat` and `modelRemoveAllFrom`, which pass only `modelOpenFlags` (no `O_CREAT`). `fsMkdir` has one caller, `syscall.Mkdir`. The extension's `Open`/`Mkdir` steps take no mode at all. `Link`, `Symlink`, `Mknod`, `Mkfifo`, the `os.Root` methods, `Openat` and `Mkdirat` are names only. |
| A11 | Group and other bits | Correctly ignored. For the owner, Linux checks the owner class only. Measured: perm 0o066 gives a 0o044 file whose owner gets `EACCES` on reopen, and dir 0o077 gives 0o055 (create in it: `EACCES`). The model is stuck on both, correctly. 0o606 and 0o640 work. |
| A12 | setuid/setgid/sticky in `perm` | Harmless for the owner. Go's `os.FileMode` octal 0o4000 is not `ModeSetuid` (that is a high bit), so `syscallMode` drops it: measured 0o4600 → 0o600. A sticky bit only restricts others' removals, and the clause's sticky case is already stated. My setgid-parent case E did not set the bit (the same `FileMode` trap: `os.Chmod(p, 0o2777)` is 0o777), so it is not evidence. Setgid changes only the group, never the owner. |
| A13 | A directory needs x to be traversed | Covered by `0o700`. Measured (example): 0o600 (no x) gives `EACCES` on create in it and on lookup below it. Files need no x. |
| A14 | `0o750`, `0o711` modes | Allowed by the model, and they work: measured create in it, list it, both fine. |
| A15 | umask with owner bits | Covered only by `33ece06905`'s environment clause (held). Measured by the example. |
| **A16** | **A default ACL on a covered directory (environment)** | **Gap G1.** Measured: see the verdict. The umask is ignored under a default ACL, and its `user::` entry masks the owner bits. Neither the stock-ext4 configuration nor `NoIoErr` says anything about default ACLs. |
| A17 | Access ACLs on environment files | Not new. `ACL_USER_OBJ` is the owner's mode bits, so the existing clause (the process may read and write every covered file) already covers them. |
| A18 | Idmapped mount, LSM, seccomp, fanotify | Already excluded by the clause. |
| A19 | Other parts' copies of `os` | None. The parts (`WalTester`, `Bbolt`, `Hraft`, `KvRaft`, the Paxos parts) resolve `_root_.Perennial.os.*`, the main `Code/os.lean`. |

## Q3: is the stuck condition too strong?

Every translated create and mkdir, found by sweeping each `FuncResolve os.{OpenFile,Mkdir,MkdirAll,WriteFile}` in
`Code/` and the parts:

| Caller | Perm |
|---|---|
| `wal.createNewWALFile`, `wal.openWALFiles` | 0o600 |
| `lib/durable.tryWrite` (four parts) | 0o600 |
| `etcdapi.snapshot`, `bank.openWitness` | 0o600 |
| `walfs` | `O_CREATE` with 0o600/0o666; `Mkdir` 0o750; the two perm-0 opens are `O_RDONLY` |
| `bboltfs`, `crashlog` | 0o666 |
| swiftpaxos/epaxos `dlog` | 0o644 |
| `fileutil` lock files, `WriteFile`, `TouchDirAll` | caller's perm, now a premise; etcd passes `PrivateFileMode` 0o600 and `PrivateDirMode` 0o700 |
| `bbolt.Open` | caller's mode (premise); etcd passes 0o600 |
| zap `newSinkRegistry` | 0o666 (and `O_APPEND`, which the extension refuses anyway) |

All of them pass the check.

The only behaviour Go has and the model lacks that a stock-ext4 deployment could use is A6: an `O_CREATE` open of an
existing file with an owner-less perm. No translated program does it. Root is also affected (with
`CAP_DAC_OVERRIDE`, root would be fine with any perm), but the model being stricter there is sound.

## Q4: does the example measure each claim on the stock-ext4 configuration as non-root?

Yes for every claim it makes. The h45 log (`measure-permowner-go1.27.3.txt`) shows `check.sh` reporting
the stock-ext4 configuration (kernel 7.0.0-1018-gcp, ext4, `data=ordered`), go1.27.3, and helpers running as uid/gid 65534. It
measures:

- files with perm 0, 0o400 and 0o200: reopen `EACCES`; 0o600, 0o644 and 0o666 work;
- directories 0o600, 0o500 and 0o300: each denies what it lacks; 0o700 works;
- umask 0o200 denies; 0o022, 0o002 and 0o077 do not;
- the root control.

Not in the example: `0o750` (the one mode a translated mkdir uses besides 0o700), `0o640`, `MkdirAll`'s
intermediate directories, the group/other contrast, and default ACLs. I measured them in my run below.
Suggestion: add `0o750` to `TestPermOwnerDir` and a default-ACL contrast to the example, since an
extension's decision should have its example (CLAUDE.md, Layout).

## Measurement (this review)

Program: `/shared/tmp/zeldovich-coordinator/issue88w/h48/permattack/main.go`. It runs as root and makes
each case's call as nobody through a re-exec, with umask 0o022. The default ACL is written as a
`system.posix_acl_default` xattr: `user::r-x`, `group::rwx`, `other::rwx`.

It ran on the VM through `/shared/tmp/vm-build.sh` (`VM_CMD`), on a filesystem made by
`fs-config/mkfs-mount.sh`. `check.sh` said the stock-ext4 configuration (kernel 7.0.0-1018-gcp, ext4, options incl. `acl`), with
go1.27.3. Full output: `/shared/tmp/zeldovich-coordinator/issue88w/h48/measure.txt`.

```
A. default ACL user::r-x on the parent
  file perm 0600: create=0 reopenRW=13 mode=0400
  dir perm 0700: mkdir=0 createIn=13 list=0 mode=0500
  mkdirall perm 0700: mkdirall=13
A'. control, no default ACL: file 0600 reopenRW=0 mode=0600; dir 0700 createIn=0 mode=0700
B. file 0640 ok (0640); 0606 ok (0604); 04600 ok (0600); dir 0750 ok; 0711 ok; mkdirall 0750: 0750,0750,0750
C. file 066: reopenRW=13 (mode 044); dir 077: createIn=13 list=13 (mode 055)
D. existing 0640 file, O_CREATE perm 0: create=0 reopenRW=0 mode=0640
E. (setup error, see A12: no setgid bit set; not evidence)
```

## Caveats

- The claim is about translated code only. A future translation of `Chmod`, `Umask`, `setxattr`,
  `Create`, `CreateTemp` or `MkdirTemp` with a body reopens the question. `Create`'s 0o666,
  `CreateTemp`'s 0o600 and `MkdirTemp`'s 0o700 would pass, but chmod, umask and setxattr would need
  stuck points of their own. This is a pin-bump check: memory "Pin bump translation check".
- A non-root deployment depends on two environment clauses together: the umask (`33ece06905`, held) and
  G1's default-ACL clause (proposed). Root needs neither.
- The spec premises are slightly stronger than Go for an existing file (A6). Harmless today.
- No Lean was built. The Lean consistency claims (premises, `CreatePermOk`) were checked by reading.

## Proposed fix for G1 (not applied)

Add to the stock-ext4 configuration's permissions environment (`env_config.go`, `Assumptions.lean`'s docstring, next to
the umask sentence):

> No covered directory has a default ACL (`system.posix_acl_default`) whose `user::` entry lacks read,
> write or search. Under a default ACL the kernel ignores the umask and masks the new inode's owner bits
> with that entry. Measured as a contrast: default `user::r-x` turns a 0o600 create into 0o400 and a
> 0o700 mkdir into 0o500, both `EACCES` for a non-root process.

The simpler form is "no covered directory has a default ACL". No translated code can set one (`setxattr`
is names only). Add the contrast to `meta_perm_owner_test.go`.

## Proposed README row (`notes/axiom-review/README.md`)

| [fs-perm-owner](fs-perm-owner.md) | the trusted os model's owner-permission stuck points (etcd-grove#88, `aa9d4f3a00` + merge `ff27258b29`): `models/os/model.go`'s `modelCreatePerm` (`OpenFile` with `O_CREATE`, `perm&0o600 != 0o600`: stuck) and `models/syscall/model.go`'s `Mkdir` (below a root, `mode&0o700 != 0o700`: stuck); the specs' perm premises; the `NoIoErr` permissions docstring | **survives; one environment gap (G1)** (2026-12-06, fresh non-author review H48, `axiom` skill; Go on the stock-ext4 configuration as nobody, go1.27.3; no Lean run): sound, since stuck only removes behaviours; the only routes to the extension's `O_CREAT` `Open` and `Mkdir` are checked; chmod/fchmod/chown/setuid/umask/setxattr/`Create`/`CreateTemp`/`MkdirTemp` are names only with no spec; `MkdirAll` passes `perm` to every level (measured); group/other bits are correctly ignored (measured 0o066/0o077 `EACCES`); 0o640/0o750/0o711 work; every translated create/mkdir passes; stricter than Go only for `O_CREATE` of an existing file (unused). **G1**: a default ACL on a covered directory overrides the umask and the owner bits (`user::r-x`: 0o600 → 0o400, 0o700 → 0o500, `EACCES`), and the stock-ext4 configuration (mounted with `acl`) does not exclude it; proposed environment clause beside `33ece06905`'s umask (not applied) |
