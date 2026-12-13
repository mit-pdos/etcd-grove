---
upstream: none
checked: 2026-12-09
links: []
blocks-proof: no
---

# bbolt: a database file Open creates is never made durable in its directory

`bolt.Open` opens its path with `O_CREATE` (`db.go:234`, `:243`) and syncs the file's data and
size on every commit (`fdatasync`), but never syncs the directory that holds the new file's name.
POSIX makes a new name durable only by an `fsync` of its directory, so after a crash the whole
file may be gone, with every commit acknowledged before the crash: a first boot's database whose
`Update`s all returned nil can come back as no database at all.

**Why not an issue:** the directory is the caller's to sync: bbolt's `Open` documents no durability of
the name, and a client that needs it syncs the directory after `Open` (etcdapi's and netscw's `Server`,
2026-12-09) or creates the file and syncs the directory before it. Without that, bbolt relies on behavior
`fsync(2)` disclaims ("Calling fsync() does not necessarily ensure that the entry in the directory
containing the file has also reached disk. For that an explicit fsync() on a file descriptor for the
directory is also needed."); not observed on the stock-ext4 configuration (measured below: on ext4 the file's `fdatasync` commits the
journal transaction that created its name). etcd's own reliance on it for `member/snap/db` is
`etcd-backend-name-lost-restart-panic.md` (fixed in the goosed fork, 2026-12-09), for its member directory
`etcd-member-dir-not-synced.md`. No test fails: on the stock-ext4 configuration the name survives, and a fault-injecting file system
that drops it would need a device-mapper or FUSE target (`/dev`), outside what this repository's tests may
touch.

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

**Measured on the stock-ext4 configuration** (2026-12-04, `TestNewFileNameSurvivesPowerLoss` in
[`bbolt-create-dir-not-synced/name_test.go`](bbolt-create-dir-not-synced/name_test.go), a module of
its own at the goosed fork `upamanyus/bbolt@c7bf5a9`, go1.27.3, Linux 7.0, run as root): ext4 with
mkfs's and mount's defaults on dm-flakey over a loop device; a fresh directory made durable, a child
process creates `dir/db` by `bolt.Open` (default options) and commits one `Update`, then the power is
cut at once (dm-flakey drops every later write, the child is killed, the filesystem unmounted and
remounted), and the directory is never synced. The file and its commit survived in **100 of 100**
trials (`BOLTNAME_MODE=commit`); after `Open` alone the file survived in 100 of 100 (`open`); the
control, a plain file written with no sync at all, was gone in 100 of 100 (`unsynced`), so the power
loss is real. ext4's `fdatasync` of the new file commits the journal transaction that created its
name, as the paragraph above says: on the stock-ext4 configuration this is not a bug. It was a gap between the stock-ext4 configuration and the Linux file
extension's model, whose `Fsync` of a file "committed no name", which made `netscw_robust`
unprovable over the model without the program syncing the directory itself
(`notes/bbolt-netscw-proof-plan.md`, F2).

**Superseded 2026-12-09 (PI: no file-system promise that fsync(2) disclaims).** From 2026-12-04 to
2026-12-09 the Linux file extension let a file's `fsync` commit its own creation (`OsState.commitCreated`),
to match the measurement above; that promise is disclaimed by fsync(2), so it was removed
(`examples/osfs/semantics/meta_file_fsync.go`, ledger 2026-12-09): a file's `Fsync` commits no name, and
the "Proof" section above holds as written (`named = false` until the client syncs the directory). The
measurement stays as evidence that the stock-ext4 configuration behaves better than the model, not as a promise.
