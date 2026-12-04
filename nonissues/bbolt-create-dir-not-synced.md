---
upstream: none
checked: 2026-12-04
links: []
blocks-proof: no
---

# bbolt: a database file Open creates is never made durable in its directory

`bolt.Open` opens its path with `O_CREATE` (`db.go:234`, `:243`) and syncs the file's data and
size on every commit (`fdatasync`), but never syncs the directory that holds the new file's name.
POSIX makes a new name durable only by an `fsync` of its directory, so after a crash the whole
file may be gone, with every commit acknowledged before the crash: a first boot's database whose
`Update`s all returned nil can come back as no database at all.

**Why not an issue:** behavior etcd does not observe in practice: on journaled ext4
(`data=ordered`, the default) and on xfs, an `fsync`/`fdatasync` of a newly created file commits
the journal transaction that created its directory entry, so the name survives with the file's
first synced commit. etcd's directories are created by `fileutil.TouchDirAll`
(`server/etcdserver/bootstrap.go:64-68, 211`), which syncs nothing (`os.MkdirAll` and a written and
removed `.touch` file, `client/pkg/v3/fileutil/fileutil.go:36-68`), so etcd relies on the same file
system behavior for its member directory too (`etcd-member-dir-not-synced.md`, found 2026-11-09).
Other file systems (and POSIX as written) do not promise it. No test here: it needs a crash
simulation of the directory (found by reading OsFs's model, D4 of `notes/osfs-ext-plan.md`, where
a created file's name is not durable until its directory is synced). A first boot whose database
vanishes is recovered by etcd from its WAL (the consistent index restarts at 0), so etcd's
correctness does not rest on it, but only before the member's first local snapshot: after one, the
restart panics (`etcd-backend-name-lost-restart-panic.md`, found 2026-11-09).

## Proof

no: bbolt's specs record it in the client-owned state (`SpecPlan/Spec/go_etcd_io/bbolt/Model.lean`,
`BoltSt.named`): a generation that starts from no file (or an empty file whose name may not be
durable: `boltFresh_alloc`) has `named = false`, and then a crash may leave no file, the empty
database (`BoltSt.recovers`). A client that needs every acknowledged commit durable from the first
boot creates the empty file and syncs its directory itself before `Open` (`fileHolds_new` then
takes it, `named = true`; A11-provability F1, `notes/specs-only/verify/repair-bbolt.md`).

## Notes

A fix in bbolt would be an `fsync` of the parent directory after `Open` creates the file (or
after `init` lays it out), as etcd's WAL does for its own files (`fileutil.Fsync` of the
directory in `wal.Create`).

**Measured on configuration C** (2026-12-04, `TestNewFileNameSurvivesPowerLoss` in
[`bbolt-create-dir-not-synced/name_test.go`](bbolt-create-dir-not-synced/name_test.go), a module of
its own at the goosed fork `upamanyus/bbolt@c7bf5a9`, go1.27.3, Linux 7.0, run as root): ext4 with
mkfs's and mount's defaults on dm-flakey over a loop device; a fresh directory made durable, a child
process creates `dir/db` by `bolt.Open` (default options) and commits one `Update`, then the power is
cut at once (dm-flakey drops every later write, the child is killed, the filesystem unmounted and
remounted), and the directory is never synced. The file and its commit survived in **100 of 100**
trials (`BOLTNAME_MODE=commit`); after `Open` alone the file survived in 100 of 100 (`open`); the
control, a plain file written with no sync at all, was gone in 100 of 100 (`unsynced`), so the power
loss is real. ext4's `fdatasync` of the new file commits the journal transaction that created its
name, as the paragraph above says: on C this is not a bug. It was a gap between C and the Linux file
extension's model, whose `Fsync` of a file "committed no name", which made `netscw_robust`
unprovable over the model without the program syncing the directory itself
(`notes/bbolt-netscw-proof-plan.md`, F2).

**The model now matches C** (decided by Upamanyu, 2026-12-04; pending the review of the trusted
change): a successful `fsync`/`fdatasync` of a file commits the file's own creation (`Fsync`'s
`OsState.commitCreated` in `GooseLang/Ext/Fs/Impl.lean`; `examples/osfs/semantics/meta_file_fsync.go`),
measured at every crash point under dm-log-writes (`notes/axiom-review/fs-newname/results.md`: the
new name with all its bytes at the sync's own flush, 5 runs each of `fsync`, `fdatasync`, an empty
file and a file in an unsynced new directory; never without a sync). So bbolt's `Open` of a new file,
whose first `fdatasync` follows the create, makes the name durable in the model too; the statement
of the "Proof" section above (`named = false` until the client syncs the directory) is now weaker
than the model allows, and the netscw proof may use the creation's commit instead.
