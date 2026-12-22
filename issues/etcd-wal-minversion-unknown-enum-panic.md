---
upstream: none
checked: 2026-12-22
links:
  - etcd-io/etcd@f85a0b355: related: the commit the test fails at (`main`, 2026-12-22)
blocks-proof: yes
---

# wal: a request with an unknown enum value crashes the member at a later downgrade

If a client has sent a request with an enum value the server does not know (for example an `Alarm`
request that asks for the alarms of type 99), a later downgrade of the cluster crashes the members
that still have that request in their WAL: the server panics while it checks which etcd version the
WAL needs.

**Expected:** a request the server accepted and committed should not make a downgrade crash the
member; the check should skip an enum value it does not know, or refuse the downgrade with an error.

**Impact:** any client that can send the request; the server logs it through raft without checking
the enum value. The value can come from a client newer than the server, as protobuf's open enums
allow. The crash needs a downgrade (`etcdctl downgrade enable`) while the request is still in the
WAL after the latest snapshot, and hits each member when it migrates its storage version. It is not
rare then: the check runs right after the cluster version drops. `RoleGrantPermission` with an
unknown permission type panics in the same check (called directly on such a log entry, not run end
to end). Releases with the WAL check (v3.6 on).

**Reproduction:** `TestDowngradeAfterUnknownEnumValue` in
[`issues/etcd-wal-minversion-unknown-enum-panic/unknown_enum_downgrade_test.go`](etcd-wal-minversion-unknown-enum-panic/unknown_enum_downgrade_test.go),
copied into `tests/integration` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1
(2026-12-22, `main`), go1.27.5 linux/amd64. It failed with this panic in 9 runs of 10 (the downgrade
also takes a snapshot, after which the check may find no such request; the clients keep sending it for
that reason):

```
$ (cd tests && go test ./integration -run '^TestDowngradeAfterUnknownEnumValue$')
panic: could not visit EnumNumber [99]

goroutine 225 [running]:
go.etcd.io/etcd/server/v3/storage/wal.MinimalEtcdVersion(...)
	server/storage/wal/version.go:68 +0xcc
go.etcd.io/etcd/server/v3/storage.(*storage).MinimalEtcdVersion(...)
	server/storage/storage.go:118 +0xb3
go.etcd.io/etcd/server/v3/storage/schema.UnsafeMigrate(...)
	server/storage/schema/schema.go:70 +0x2db
go.etcd.io/etcd/server/v3/etcdserver.(*serverVersionAdapter).UpdateStorageVersion(...)
	server/etcdserver/adapters.go:84 +0x1a7
```

**Cause:** [`visitEnumNumber`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/storage/wal/version.go#L221-L232)
uses the enum number as an index into the enum's declared values and returns an error when it is out
of range; [`MinimalEtcdVersion`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/storage/wal/version.go#L60-L72)
panics on any error. Nothing before it rejects the value:
[`Alarm`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/v3_server.go#L806-L812) proposes the client's request as it is.

## Proof

yes: the proof sidesteps the bug with an invariant that excludes enabled downgrades. `UnsafeMigrate` calls `MinimalEtcdVersion` only
when the target is below the stored storage version. The proof of `EtcdServer.monitorStorageVersion` (2026-12-22, #102 item 11 stage 2)
shows it never is: the cluster version is 3.0 or the server's major.minor (`apply.clusterMMOk`, #102 item 10), and the stored version is
at most the server's (`storageVersionOk`, the backend's invariant). The premise of `schema.UnsafeMigrate.spec` that excludes the call is
where the proof records this bug. The verified workloads never enable an allowed downgrade, so they do not reach it; a workload that
really downgrades would. The review of the axiom this replaced, with a program that needs no downgrade request:
`notes/axiom-review/monitorstorageversion.md`.

## Fix

Not written. `visitEnumNumber` should look the value up by its number (`enum.Values().ByNumber(number)`)
and treat an unknown one as unannotated.

## Notes

GitHub's issue and pull request search for `could not visit EnumNumber` and `visitEnumNumber` found
nothing. With `AlarmType_NONE` in place of 99 an earlier version of the test (one client) passed 3 runs of 3.
