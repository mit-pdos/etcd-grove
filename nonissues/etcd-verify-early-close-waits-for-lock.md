---
upstream: none
checked: 2026-12-25
links:
  - etcd-io/etcd#22519 issue closed: related, not this: the same check panics on a WAL with no valid snapshot entry
blocks-proof: no
---

# embed: with `ETCD_VERIFY=all`, a second etcd on the same data directory hangs instead of reporting that its address is in use

Start etcd twice with the same configuration and `ETCD_VERIFY=all` (or `storage_wal`). The second process should exit with "address already in use".
It should instead wait for as long as the first one runs.

**Why not an issue:** found by code reading, not run. `ETCD_VERIFY` is a switch for etcd's own tests, and without it the second process exits as expected.

**How** (the fork at the revision `etc/goose.py` pins): the peer listener fails, and `StartEtcd`'s deferred function calls `Etcd.Close` (`server/embed/etcd.go`,
`StartEtcd`). `Close` ends with `verify.MustVerifyIfEnabled`, also when no server was ever made. `verify.Verify` (`server/verify/verify.go`) opens the database
with `backend.NewDefaultBackend`, whose bbolt `Timeout` is zero: bbolt then waits for the file lock with no limit. The first process holds that lock. `Verify`'s
comment says that it "is expected to work on not-in-use data model".

## Proof

no: the specs of `StartEtcd` and of the early `Close` are for a process with `ETCD_VERIFY` unset (`etcdVerifyUnset`), which the deployment's environment gives.

## Notes

A fix would run the check only if `Close` stopped a server (`e.Server != nil`). Upstream searched 2026-12-25 (`gh search issues`: "ETCD_VERIFY hang",
"ETCD_VERIFY StartEtcd", "MustVerifyIfEnabled").
