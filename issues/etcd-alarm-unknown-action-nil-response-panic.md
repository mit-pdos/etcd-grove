---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---
# etcdserver: an Alarm request with an unknown action crashes the member that receives it

A Maintenance `Alarm` request whose `action` is not `GET`, `ACTIVATE` or `DEACTIVATE` (for example
`3`: protobuf enums are open, any value decodes) makes the member that serves it panic with a nil
pointer dereference in its gRPC handler, which takes the whole process down. With auth disabled (the
default) any client can send it; with auth enabled, a root user.

**Expected:** the request should fail with an `InvalidArgument` error (or answer an empty response), as
the other Maintenance requests do for malformed input; a client request should never crash the server.

**Impact:** every release with the v3 Alarm API; any deployment whose clients can reach the gRPC port
(or the gRPC gateway, `{"action": 3}`) with auth disabled. `etcdctl` and `clientv3` only send the
three defined actions, so it takes a hand-built request.

**Reproduction:** `TestV3AlarmUnknownAction` in
[`issues/etcd-alarm-unknown-action-nil-response-panic/v3_alarm_unknown_action_test.go`](etcd-alarm-unknown-action-nil-response-panic/v3_alarm_unknown_action_test.go), copied into
`tests/integration` at etcd-io/etcd@79f496b3bdcd88ef598ac682461e08e57c407243 (2026-12-10), go1.27.5:

```
$ go test ./integration/ -run 'TestV3AlarmUnknownAction$' -count=1
panic: runtime error: invalid memory address or nil pointer dereference
[signal SIGSEGV: segmentation violation code=0x1 addr=0x8 pc=0xe9ecb9]

goroutine 323 [running]:
go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc.(*maintenanceServer).Alarm(...)
	.../server/etcdserver/api/v3rpc/maintenance.go:263 +0x39
go.etcd.io/etcd/server/v3/etcdserver/api/v3rpc.(*authMaintenanceServer).Alarm(...)
	.../server/etcdserver/api/v3rpc/maintenance.go:377 +0x8f
...
FAIL	go.etcd.io/etcd/tests/v3/integration	0.159s
```

The same test fails the same way at the goose fork's pin (upamanyus/etcd `ffcd2bf6e`, go1.27.3).

**Cause:** the request is proposed and applied like any other; the applier's
[`applierV3backend.Alarm`](https://github.com/etcd-io/etcd/blob/79f496b3bdcd88ef598ac682461e08e57c407243/server/etcdserver/apply/backend.go#L109-L136) returns `nil, nil` for an
action it does not know (`default`, [L133](https://github.com/etcd-io/etcd/blob/79f496b3bdcd88ef598ac682461e08e57c407243/server/etcdserver/apply/backend.go#L133)), so
[`EtcdServer.Alarm`](https://github.com/etcd-io/etcd/blob/79f496b3bdcd88ef598ac682461e08e57c407243/server/etcdserver/v3_server.go#L806-L812) returns a nil `*AlarmResponse` with
a nil error, and [`maintenanceServer.Alarm`](https://github.com/etcd-io/etcd/blob/79f496b3bdcd88ef598ac682461e08e57c407243/server/etcdserver/api/v3rpc/maintenance.go#L258-L268)
reads `resp.Header` without a nil check. etcd's gRPC server installs no panic recovery.

## Proof

no: `maintenanceServer.Alarm` is names only (the contract `guardedOk2` of
`authMaintenanceServer.Alarm.spec`) and no top-level result's driver sends an Alarm request. The proved
specs are true of it: `applierV3backend.Alarm.spec` allows `nil, nil` for any other action, and
`EtcdServer.Alarm.spec` (#89 step 5, `authEntryOut`) allows a null response on success. A proof of
`maintenanceServer.Alarm` would need the fix or a premise that the action is one of the three.

## Fix

Not written. Either `applierV3backend.Alarm` answers an empty `&pb.AlarmResponse{}` for an unknown action
(no state change, as `ACTIVATE` of `NONE` does), or the gRPC layer refuses it before proposing
(a new `InvalidArgument` error, as `ErrGRPCInvalidSortOption` is for ranges), which also keeps the useless entry out
of the log; the nil check in `maintenanceServer.Alarm` alone would still answer `nil` to the client.

## Notes

Found by reading while specifying `EtcdServer.Alarm` (#89 step 5, 2026-12-10). Not a security report
under etcd's threat model: with auth enabled only an admin can send a non-`GET` action, and with auth
disabled every client is trusted; it is a robustness bug (a client request crashes the server).
