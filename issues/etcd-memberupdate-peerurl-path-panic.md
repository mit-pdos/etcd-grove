---
upstream: none
checked: 2026-12-12
links:
blocks-proof: no
---
# etcdserver: MemberUpdate with a peer URL that has a path crashes every other member

A `MemberUpdate` gRPC call whose new peer URLs include one with a path (for example
`http://10.0.0.3:2380/x`) is accepted, committed and applied. Every member other than the updated one
then panics in its apply loop (`failed NewURLs`) and exits. One admin request takes down the rest of
the cluster.

**Expected:** the server should reject such a request with an error, as it does for `MemberAdd`:
`ClusterServer.MemberAdd` validates its URLs with `types.NewURLs` and answers
`URL must not contain a path`. The cluster should keep serving.

**Impact:** any client of the public gRPC `Cluster` service that does not validate the URLs itself,
for example a client in another language, a proxy, or a hand-written gRPC call. The default
configuration is affected, and the request needs only the permission `MemberUpdate` already needs
(none with auth off, admin with auth on). The Go client `clientv3.Cluster.MemberUpdate` validates the
URLs before sending (`URL must not contain a path`), so `etcdctl member update` does not trigger it.
The URL is also refused if it has no `host:port`, or if its scheme is not `http`, `https`, `unix` or
`unixs`.

**Reproduction:** `TestMemberUpdatePeerURLWithPath` in
[`issues/etcd-memberupdate-peerurl-path-panic/memberupdate_test.go`](etcd-memberupdate-peerurl-path-panic/memberupdate_test.go),
copied into `tests/integration/memberupdatepanic` at etcd-io/etcd@175b34a94ac1af47ca00c2bdac1f81a7bc120b98
(2026-12-11), go1.27.3. The same happens at the fork pin `8b012706e4ed`.

```
$ go test -tags memberupdatepanic ./integration/memberupdatepanic -count=1 -v
    logger.go:146: ... PANIC	m1	failed NewURLs	{"member": "m1", "urls": ["http://127.0.0.1:2380/members/promote"], "error": "URL must not contain a path: http://127.0.0.1:2380/members/promote"}
    logger.go:146: ... PANIC	m1	execute job failed	{"member": "m1", "job": "server_applyAll", "panic": "failed NewURLs"}
panic: failed NewURLs [recovered]
	panic: execute job failed
FAIL	go.etcd.io/etcd/tests/v3/integration/memberupdatepanic
```

**Cause:** `ClusterServer.MemberUpdate` (`server/etcdserver/api/v3rpc/member.go`) passes
`r.PeerURLs` to `EtcdServer.UpdateMember` unchecked. `MemberAdd`, in the same file, calls
`types.NewURLs` first. `RaftCluster.ValidateConfigurationChange` checks an update only for URLs that
another member already uses (`server/etcdserver/api/membership/cluster.go`, `ConfChangeUpdateNode`).
On apply, `applyConfChange` calls `transport.UpdatePeer(m.ID, m.PeerURLs)` on every member except the
updated one (`server/etcdserver/server.go`). That calls `types.NewURLs` and on its error calls
`Logger.Panic("failed NewURLs", ...)` (`server/etcdserver/api/rafthttp/transport.go`, `UpdatePeer`).

## Proof

no: `Cluster/MemberUpdate` has no entry in the dist deployment's service table (`etcdSvc`,
`Proof/.../examples/etcd/dist/S2Interim.lean`), so no verified client sends it. It matters to the
peer-URL shape argument of the promote exclusion (rpc-serve, 2026-12-12): with auth off, a cluster
store peer URL is plain because `NewURLs` checked it, and `MemberUpdate` is the one path that skips
the check.

## Notes

The fix is to validate in `ClusterServer.MemberUpdate` as `MemberAdd` does. Not tested: whether a
restart replays the committed entry and panics again. The entry stays in the WAL, and the replay
calls `UpdatePeer` for a peer that exists, so this looks likely. Found by code reading while checking
which senders reach peer URLs for the promote exclusion.
