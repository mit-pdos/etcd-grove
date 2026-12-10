---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---

# etcdserver (the Goose fork only): `bootstrapBackend` syncs the backend's directory only when the file was absent at `Exist`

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

no: the robust model's crash is a machine crash (the tree reverts to its durable state), and the proof's
`FsNoErrAll` rules out `syncBackendDir`'s error return. A process restart that keeps the OS's tree is not a
transition of the model. `bootstrapBackend.spec`'s first start exports the sync's `osCommitLb` through the
caller's sync law (`bootSyncLaw`, #92 item 8, 2026-12-10) only on the `!beExist` path, as Go does.

## Notes

A fix in the fork would call `syncBackendDir` whatever `beExist` is (one directory fsync per start), or
whenever the opened file is the empty database `init` leaves.
