---
upstream: none
checked: 2026-12-09
links:
  - etcd-io/etcd#22189 issue open: related, not this path (the same closed-backend read, from `Maintenance/Status` during shutdown)
  - etcd-io/etcd#21873 pr closed: the same class (a holder of `s.be` using it across `applySnapshot`'s swap and close), for `monitorKVHash`
  - etcd-io/etcd#20553 pr merged: the same class for `Defragment` (it now holds `bemu`); does not touch `Snapshot`
blocks-proof: no
---

# etcdserver: a Maintenance `Snapshot` request racing a snapshot install can stop the member

A client's `Maintenance/Snapshot` stream can reach the backend that a concurrent install of a leader's
snapshot is replacing. If the install swaps the backend and its goroutine closes the old one before the
handler uses it, the handler commits and begins a transaction on a closed bbolt database. The member then
exits through `lg.Fatal` or panics on a nil read transaction.

**Why not an issue:** found by code reading, no test. The window is the time between the handler's
`ms.bg.Backend()` and its use, overlapping an install and the old backend's `Close`.

**How** (upamanyus/etcd `94728676f`):
- The handler fetches the backend twice without holding `bemu` across the use
  (`server/etcdserver/api/v3rpc/maintenance.go:141`: `ReadStorageVersion(ms.bg.Backend().ReadTx())`;
  `:146`: `ms.bg.Backend().Snapshot()`). `EtcdServer.Backend` takes `bemu.RLock` only to read the pointer
  (`server/etcdserver/server.go:2429-2433`).
- `applySnapshot` swaps `s.be` under `bemu` (`server.go:1114-1116`) and then closes the old backend in a
  goroutine nobody waits for (`server.go:1151-1159`). `backend.Close` stops the batch loop with
  `CommitAndStop` and closes the bbolt database (`server/storage/backend/backend.go:484-489`).
- On the closed backend:
  - `backend.Snapshot` calls `batchTx.Commit` (`backend.go:385`). That runs the pre-commit hooks on the
    committed transaction (`server/storage/backend/batch_tx.go:381-384`) and begins a new read transaction
    on the closed database.
  - It then calls `b.db.Begin(false)`, whose error is fatal (`backend.go:389-392`).
  - `ReadStorageVersion` at `:141` reads through a read transaction the stop has reset.
- `Defragment` holds `bemu` for the whole call since the fork (`server.go:970-982`); `Snapshot`,
  `Status`'s size reads (`maintenance.go:280-281`) and `Hash` do not.

## Proof

no: the inner `maintenanceServer.Snapshot` is translated names-only and its contract is the premise
`guardedSnapOk` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvAuthAdmin.lean:96`), which no
linked result discharges; the dist example's clients send no `Snapshot` request.

## Notes

Found while sketching the data component's live-install phase (#92, H7). A test would run an integration
cluster that installs a snapshot on a follower while a client streams `Snapshot` from it, with a failpoint
before `oldbe.Close()`'s goroutine runs and one in the handler between `Backend()` and `Snapshot()`.

An attempt without failpoints (2026-12-22, at the goosed fork's `7231ab3594c`: 16 clients
streaming `Snapshot` from a follower while it installs a snapshot, 3 runs, one install in each) did not hit
the window. The read gate proposed for `etcd-read-after-backend-close-panic` does not close it: the gate is
open during an install. The `Hash` RPC had the same fault (`store.hash` read `s.b` with no lock); upstream
fixed it in #22609.
