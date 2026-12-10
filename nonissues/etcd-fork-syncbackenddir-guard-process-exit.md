---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver (the Goose fork only): `bootstrapBackend` syncs the backend's directory only when the file was absent at `Exist` (hardened in the fork, `1ef5a1eae`)

The fork's fix for `member/snap/db`'s name (upamanyus/etcd `ffcd2bf`, `server/etcdserver/bootstrap.go:332-340`)
fsyncs `member/snap` (`syncBackendDir`, `:289-299`) right after `OpenBackend` creates the file, guarded by
`!beExist` (`fileutil.Exist(cfg.BackendPath())`, `:323`). If the process exits between `OpenBackend` (`:326`)
and the sync's success, while the OS keeps running (a kill, or `syncBackendDir`'s own error return at `:337`,
after which the deferred `be.Close()` runs and `bootstrap` fails), the file stays named in the page cache, but
the name is not durable. The next start reads `beExist = true` and never syncs the directory, so the first
commits (`CreateMetaBucket`, `:342`, and every later one) go to a file whose name a later power loss can drop:
the state `etcd-backend-name-lost-restart-panic.md` describes, which the fix was meant to close.

**Why not an issue:** it was found by code reading, in the fork's own durability change. Upstream syncs no
directory for the backend at all. Reaching it needs a process exit without an OS crash inside a short window,
then a power loss before the directory is synced for another reason. On configuration C the name survives
anyway, because ext4's `fdatasync` of the new file commits the journal transaction that created it (measured,
`bbolt-create-dir-not-synced.md`). No test: dropping the name needs a fault-injecting block device (`/dev`).

## Proof

no. The crash sequence is (1) `OpenBackend` creates `db`, (2) the process exits before `syncBackendDir` returns,
with the OS up, (3) the process starts again, reads `beExist = true` and commits to `db` without a directory sync,
(4) a power loss. The model excludes step 2 and so never reaches step 3:
- the robust model's only crash is a machine crash (`DistCrashNsteps`), at which the tree reverts to its durable
  state, so a restart never sees a name the previous run left undurable;
- `FsNoErrAll` rules out `syncBackendDir`'s error return, the one exit Go itself takes inside the window.
It covers a machine crash at any point of the window: before the sync, `db`'s name may be lost and the data
store's `dataGoneTie` (`.opened`) says the only data is `init`'s `∅`; after it, the name is durable (`.moved`). `bootstrapBackend.spec`'s first start exports the sync's `osCommitLb` through the
caller's sync law (`bootSyncLaw`, #92 item 8, 2026-12-10): before the fork fix below only on the `!beExist`
path, as Go did; since it, on every first start.

## Notes

**Fixed in the fork, 2026-12-10, as hardening** (Upamanyu's decision, #84 7593617885 item 5; coordinator-E
7593763082): upamanyus/etcd `1ef5a1eae`, branch `goose-lean-syncbedir/2026-12-10` on `ffcd2bf`, calls
`syncBackendDir` on every start, whatever `beExist` is (one directory fsync per start; `bootstrap.go:332-339`).
`etc/goose.py` pins it. The window is real under POSIX `fsync(2)`, which the Linux file extension's model
follows, but no Go test shows it: on configuration C the name survives anyway, since bbolt's `init` `fdatasync`s
the new file (`db.go:744`, `:753`, whatever `NoSync` is) and on ext4 that commits the journal transaction that
created the name (dm-flakey, 100 of 100 power losses after `bolt.Open`: `bbolt-create-dir-not-synced.md`). An exit
inside `bolt.Open` before that `fdatasync` leaves an empty file, which the restart's `bolt.Open` initializes and
`fdatasync`s, committing the earlier transaction too (jbd2 commits in order; argued, not measured). So this is
hardening, as `ffcd2bf` was, not a demonstrated bug. With the sync unconditional, `bootstrapBackend.spec`'s first
start exports the sync's `osCommitLb` whatever `beExist` is: the path row's frame is the caller's synced `Qs0`
(before, `Qs0` only on `!beExist`).
