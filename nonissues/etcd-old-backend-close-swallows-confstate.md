---
upstream: none
checked: 2026-12-09
links:
  - etcd-io/etcd#21873 pr closed: related class (the old backend used across `applySnapshot`'s swap and close); not this write
blocks-proof: no
---

# etcdserver: after a snapshot install, the old backend's last commit can take the next membership change's ConfState

After a member installs a leader's snapshot, the old backend is closed in a goroutine, and its final commit
runs the backend hooks that the new backend shares. If a membership change is applied before that commit,
the commit writes the change's ConfState into the replaced (unnamed) db file and clears the pending flag. The
new backend's stored ConfState then stays at the snapshot's until the next membership change.

**Why not an issue:** found by code reading, no test. etcd does not read the stored ConfState on any server
path: `schema.UnsafeConfStateFromBackend` has no caller outside tests, and `verify.Verify` does not compare
it (`server/verify/verify.go:85-86`, a TODO). So nothing observable goes wrong.

**How** (upamanyus/etcd `94728676f`):
- One `BackendHooks` serves both backends: `srv.beHooks` (`server/etcdserver/server.go:340`) is passed to
  `OpenSnapshotBackend` (`server.go:1080`).
- `applySnapshot` starts `go oldbe.Close()` (`server.go:1151-1159`) and returns. The same apply goroutine
  goes on to the batch's entries (`applyAll`, `server.go:994-995`). A conf change there calls
  `s.beHooks.SetConfState` (`server.go:2068`), which sets `confStateDirty` (`server/storage/hooks.go:56-61`).
- `Close` stops the old batch loop (`server/storage/backend/backend.go:484-486`), which runs `CommitAndStop`
  (`backend.go:473-474`). That commit is unconditional (`batch_tx.go:281-284`: `stop` skips the
  no-pending check) and calls `OnPreCommitUnsafe` first (`batch_tx.go:381-384`). The hook writes the dirty
  ConfState into the old database and clears the flag (`hooks.go:49-52`).
- The new backend's later commits find the flag clear and do not write the ConfState.

## Proof

no: the stored ConfState is part of the proof's crash image (`confRowW`, the configuration at the image's
index or the next, `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCrashImage.lean:161-163`), which such an
image would falsify. But no proved statement asserts it at a commit after a live install:
- The live install is proved only without a crash promise (`renStep_plain`, the header of
  `Proof/go_etcd_io/etcd/server/v3/storage/backend/RenStep.lean`).
- The run-time commit certificate (`kbIcLaw` at `srvICF`) is open
  (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/KBStep.lean:10`).
- The hooks' lock invariant does not say which backend holds the ConfState: `csInv`, an existential pointer
  and flag (`Proof/go_etcd_io/etcd/server/v3/storage/InvHooks.lean:191-193`).
- The dist example applies no membership change after its initial ones. An install's index is past them,
  so no conf change follows an install there.

A crash-aware run proof over a deployment with membership changes would need `confRowW` weakened for the
stored ConfState, or a fork fix (the old backend's hooks set to nil before `Close`, or the dirty flag kept
per backend).

## Notes

Found while sketching the data component's live-install phase (#92, H7).
