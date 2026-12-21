---
upstream: none
checked: 2026-12-21
links:
  - etcd-io/etcd#5793 pr merged: the auth revision, which catches stale JWT tokens but not simple tokens (their auth info takes the store's current revision)
blocks-proof: no
---

# auth: a password change or user deletion leaves the user's simple tokens valid on a member that catches up by snapshot

With the simple token provider, `UserChangePassword` and `UserDelete` invalidate the user's tokens
when a member applies them (`store.go:534`, `store.go:492`: `tokenProvider.invalidateUser`). A
member that learns of the change by installing a snapshot does not: `EtcdServer.applySnapshot` calls
`authStore.Recover` (`server.go:1166`), which reloads users, roles and the auth revision from the
snapshot's backend but never touches the token map (`store.go:401-418`). After a password change, a
client holding a token from before it keeps access through that member: `tokenSimple.info` stamps
the auth info with the store's current revision (`simple_token.go:202-213`), so the revision check
(`store.go:879`) passes, and the user still holds its roles. Likewise `AuthDisable` installed by
snapshot does not clear the tokens (`Recover` calls `tokenProvider.enable()` only, never
`disable()`; `simple_token.go:191-200` is what clears them), so tokens from before a disable are
valid again after a re-enable on such a member. (After `UserDelete` the token stays in the map, but
the permission check finds no user, `store.go:891-894`: requests are refused.)

**Why not an issue:** (yet) found by code reading while designing #101 item 6's workload; the test
below exercises the auth store through its public API as `applySnapshot` does, at the fork pin, not
an end-to-end cluster (a member partitioned while the change is applied and snapshotted, then caught
up by snapshot) at an upstream commit. Either test moves it to `issues/`.

## Proof

no: no workload changes a password or disables auth today. The authAdmin workload proposed for #101
item 6 (`examples/etcd/dist/client/authadmin.go`) does not check the old token after
`UserChangePassword` for this reason: it checks a client that authenticates with the old password
(`Authenticate` checks it after a read index, `v3_server.go:841`, `:856`), and refusals after
`UserDelete` (user lookup), not token invalidation. No premise is added.

## Notes

The test,
[`nonissues/etcd-auth-snapshot-keeps-invalidated-token/token_snapshot_test.go`](etcd-auth-snapshot-keeps-invalidated-token/token_snapshot_test.go)
(`server/auth`, package `auth_test`), fails at the fork pin `upamanyus/etcd@a6650bcb13a0` (go1.27.3):
`after the password change was installed by a snapshot, the token from before it is still valid
(user "w", auth revision 8, the store's 8) and its Put is permitted`; its control (the change applied
as an entry invalidates the token) passes. A fix: `Recover` resets the simple token map (it cannot
know which users changed), or the simple token records the revision it was issued at and `info`
returns that, as JWT's does.
