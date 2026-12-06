---
upstream: none
checked: 2026-12-05
links:
  - etcd-io/bbolt#567 issue closed: related, a different outcome of a power loss during init (a file that never opens)
blocks-proof: yes
---

# bbolt: after a power loss while creating a database, a read transaction's pages are overwritten by later writes

A power loss while bbolt creates a new database can leave a file whose first meta page (transaction
ID 0) is whole and whose second is lost or torn. `Open` accepts the file, and read transactions then
have ID 0; with such a read transaction open, bbolt frees the pages it reads after two write
transactions, and the third reuses and overwrites them: the read transaction sees keys that did not
exist in its snapshot, or reads a non-tree page as its root (its cursor loops, allocating until the
process runs out of memory).

**Expected:** a read transaction should keep "a consistent view of the database" until it is closed,
as the [README](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/README.md#read-only-transactions)
says, also a long-running one ([`DB.Begin`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/db.go#L749-L767):
"a snapshot transaction"), and `Open` should not accept a file a crash during `init` left in a state
the rest of bbolt does not handle.

**Impact:** a database's first creation (every etcd member's first start creates its backend) and a
power loss in a window of one write and one `fdatasync`; then any process that keeps a read
transaction open across writes (etcd's backend keeps one open at all times, its concurrent read
transactions are routine). Every release through v1.5.0 and `main`
(`17875a2941fa`, 2026-12-04).

**Reproduction:** `TestTornInitReaderSnapshotOverwritten` in
[`bbolt-init-torn-meta-reader-pages-reused/torn_init_test.go`](bbolt-init-torn-meta-reader-pages-reused/torn_init_test.go)
(its own module, using bbolt's public API), against etcd-io/bbolt@e7a8b2dd498494a3766ba24dd94d3509e5588485
(v1.5.0, the version etcd's `go.mod` uses; `go.upstream.mod`), go1.27.1 linux/amd64. It creates a
database, closes it, zeroes its second meta page (or the first half of it), opens it with etcd's
backend options (and with the defaults), begins a read transaction, and commits one bucket per write
transaction:

```
$ go test -modfile=go.upstream.mod -count=1 .
    --- FAIL: TestTornInitReaderSnapshotOverwritten/meta1-zero/etcd (0.04s)
        torn_init_test.go:82: reader's txid: 0
        torn_init_test.go:118: the open read transaction now lists ["bucket0" "bucket1" "bucket2" "bucket3"]; its snapshot listed []
        torn_init_test.go:120: after 4 commits, page 3, the root of the open read transaction's (txid 0) snapshot, was overwritten (page id 3, flags 0x2, count 4): it was reused while the transaction reads it
    --- FAIL: TestTornInitReaderSnapshotOverwritten/meta1-zero/default (0.03s)
        torn_init_test.go:82: reader's txid: 0
        torn_init_test.go:120: after 3 commits, page 3, the root of the open read transaction's (txid 0) snapshot, was overwritten (page id 3, flags 0x10, count 4): it was reused while the transaction reads it
    --- FAIL: TestTornInitReaderSnapshotOverwritten/meta1-first-half-lost/etcd (0.04s)
    --- FAIL: TestTornInitReaderSnapshotOverwritten/meta1-first-half-lost/default (0.03s)
FAIL
```

(With the default options the reader's root page becomes a freelist page, flags `0x10`; listing it
made the cursor allocate until the process ran out of memory, so the test checks the page's bytes
first.) The same output at `main` (`17875a2941fa`) and at the goosed fork before the fix
(`go.oldpin.mod`, `upamanyus/bbolt` `9084601`).

The file is reachable: `init` writes the two meta pages (transaction IDs 0 and 1) in one write of
consecutive pages (upstream: all four pages in one write) before an `fdatasync`; ext4 makes no write
of several blocks atomic and persists each 4 KiB block (and, within a block, each sector)
independently, so a power loss before the sync completes can keep meta page 0 and not meta page 1.
The test builds that image directly instead of cutting power: this host has no `dm-flakey`
(the harness of `bbolt-reader-sees-unsynced-commit` needs it).

**Cause:** `Open` uses the valid meta of the higher transaction ID
([`db.meta`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/db.go#L1141)),
here meta 0, so read transactions have ID 0. The freelist releases the pages pending between open
readers with `releaseRange(minid, tid-1)` for each reader's ID
([`ReleasePendingPages`](https://github.com/etcd-io/bbolt/blob/e7a8b2dd498494a3766ba24dd94d3509e5588485/internal/freelist/shared.go#L153),
called by every write transaction's `beginRWTx`); for ID 0, `tid-1` wraps to `MaxUint64`. The first
call skips the pending pages (`lastReleaseBegin == 0`), but sets their `lastReleaseBegin` to 1; the
second call's `releaseRange(0, MaxUint64)` then releases every page freed since, including the pages
of the reader's snapshot, and the next write allocates them. A database `init` completed never has a
current meta of ID 0 (meta 1 has ID 1 and IDs only grow), so only a torn `init` leads here.

## Proof

yes: the bbolt proof's `Open` (B7, the crash-aware first `Open`, `notes/bbolt-durability-core.md`)
admits the partly initialized file a crash in `init` leaves, and the freelist's
`ReleasePendingPages` spec needs every reader's txid at least 1 (`readersOk`,
`SpecPlan/Spec/go_etcd_io/bbolt/internal/freelist/Interface__ReleasePendingPages.lean`;
`fileHolds`' current meta of txid at least 1, `Spec/go_etcd_io/bbolt/Api.lean`). The fix the proof
needs is on the goosed fork (below), not yet in `etc/goose.py`'s pin.

## Fix

The goosed fork's fix, decision (a) (Upamanyu, 2026-12-05): `upamanyus/bbolt` branch
`goose-lean-init-torn`, `8ca0aa7` (on `goose-lean-metasync` `9084601`; pseudo-version
`v0.0.0-20261205174812-8ca0aa7c0435`). `needsInit` initializes again a file of at most four pages
holding only `init`'s bytes and zeros (not `init`'s whole image) unless **both** meta pages are
valid metas; before, a valid meta over the pages it names kept it. Such a file holds no committed
data, so initializing it again loses nothing: before `init`'s second `fdatasync` completes nothing
was committed, and any commit that writes data allocates a page past the fourth and grows the file.
A file with both metas valid, larger than four pages, or holding a byte `init` does not write
(another page size's database, a damaged file) keeps the existing path. `TestOpen_TornInitMetaReaderPagesKept`
(`init_crash_test.go`) fails without it; this directory's `go.mod` uses the fixed commit, and the
test passes there (`reader's txid: 1` in every case).

Upstream, where `Open` has no recovery of an interrupted `init`, the same rule applies at `Open`: a
writable `Open` of a file of at most four pages without two valid metas re-runs `init` (with
etcd-io/bbolt#567's fix, `init` writing the data pages and syncing before the metas).

## Notes

Supersedes `nonissues/bbolt-txid0-reader-release.md` (code reading, 2026-11-04; reachable after a
crash per its 2026-12-05 correction, #88 B7). A reader at txid `MaxUint64` is the mirror case
(`tid+1` wraps), not reachable in practice. A second candidate fix, (b) `init` writes meta page 1,
syncs, then meta page 0, was not chosen.
