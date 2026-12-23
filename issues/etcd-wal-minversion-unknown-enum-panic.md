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

**Impact:** any client that can send the request, for example one newer than the server: the value
is logged through raft unchecked. The crash needs a downgrade (`etcdctl downgrade enable`) while the
request is still in the WAL after the latest snapshot, and hits each member when it migrates its
storage version. `RoleGrantPermission` with an unknown permission type panics in the same check
(called directly on such a log entry, not run end to end).

**Reproduction:** `TestDowngradeAfterUnknownEnumValue` in
[`issues/etcd-wal-minversion-unknown-enum-panic/unknown_enum_downgrade_test.go`](etcd-wal-minversion-unknown-enum-panic/unknown_enum_downgrade_test.go),
copied into `tests/integration` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1
(2026-12-22, `main`), go1.27.5 linux/amd64. It failed in 25 runs of 25, 20 of them with this
panic; in the others the member exits first with `failed to save Raft hard state and entries: ... file
already closed`, because the check closes the WAL before it panics.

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

yes: a client may list alarms of an unknown type and then downgrade the cluster, and that crashes a member. Fixed in the fork: the
pin is `3a7049410` (`etc/goose.py`, branch `goose-lean-enumfix/2026-12-22`), the fix below on `7231ab359`. `version.go` is not
translated, so no translation changes. No verified workload enables a downgrade.

The fix alone does not make the axiom `EtcdServer.monitorStorageVersion.implOk` (`ImplOk.lean`) true. It says the storage version's
monitor never panics, and says nothing of the server's WAL, but where the storage must go down to a lower cluster version:

- `storage.MinimalEtcdVersion` closes the server's WAL and puts a reopened one in its place, which no spec says; it panics if
  reopening or reading it fails;
- `wal.MinimalEtcdVersion` still panics on an entry with a `DowngradeVersionTest` whose version does not parse. By reading, no client
  request leads to one: nothing in the server sets that field, only a peer or a test could.

Both are out of reach since the proof shows that the storage version never goes down (`EtcdServer.monitorStorageVersion` proved over its
body, 2026-12-22, #102 item 11 stage 2; the axiom is gone): the cluster version is 3.0 or the server's major.minor (`apply.clusterMMOk`), and
the stored version has patch 0 (`storageVersionOk`, the backend's invariant). The premise of `schema.UnsafeMigrate.spec` that excludes the
call to `MinimalEtcdVersion` is where the proof records it. A workload that really downgrades would reach the call.

## Fix

**Branch**: `fix/etcd-wal-minversion-unknown-enum-panic` in `~/etcd-fixes/etcd-wal-minversion-unknown-enum-panic` (upamanyus/etcd, not pushed): 1a3f36358 test, 45ee20e6f fix
**Base**: etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1

Both commits are in [`fix.patch`](etcd-wal-minversion-unknown-enum-panic/fix.patch) (`git am`). With the fix the test passed in 40 runs
of 40, and the tests of `server/storage/...` and `server/etcdserver/version` pass.

**PR draft**:

Title: wal: skip unknown enum values in the WAL's minimal version

[`visitEnumNumber`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/storage/wal/version.go#L221-L232) uses an enum number as an index into the enum's declared values and returns an error when it is out of range, on which [`MinimalEtcdVersion`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/storage/wal/version.go#L60-L72) panics. Protobuf enums are open, so a request in the WAL can hold an undeclared number. This PR looks the value up by its number and skips an unknown one, which has no version annotation.

The first commit adds a test of the issue's example and two unit test cases, which fail on `main`; the second, the fix, makes them pass.

**If a reviewer asks**:

- *Why skip the value rather than refuse the downgrade?* An unknown field in the same request is skipped already: protobuf's `Range`
  does not visit it. The check asks which version is needed for what this member used, and it did not use a value it does not know.
- *Why not reject the value in the request?* The request would then fail where it succeeds today, every request with an enum would
  need the check, and a WAL that has such an entry already would still panic.
- *Does looking up by number change known values?* No. In every enum of etcd's and raft's protos the numbers are the indexes
  (checked over the registered descriptors), so the old lookup found the right value; the new one does not depend on that.
- *Other callers?* `visitEnumNumber` has one, `visitMessage`. `visitEnumDescriptor` (for `VisitFileDescriptor`, used by
  `tools/proto-annotations`) walks the declared values and never sees an unknown number.
- *Why does the integration test keep sending the request?* The downgrade takes a snapshot, and the check reads only the entries after
  it. The unit cases (`TestEtcdVersionFromMessage`) are deterministic.

## Notes

GitHub's issue and pull request search (2026-12-22) for `visitEnumNumber`, `could not visit EnumNumber`, `MinimalEtcdVersion panic`,
`unknown enum downgrade` and `downgrade panic WAL alarm` found nothing about this bug. With `AlarmType_NONE` in place of 99 an earlier
version of the test (one client) passed 3 runs of 3. `etcdutl migrate` to a lower version runs the same check (read, not run).
