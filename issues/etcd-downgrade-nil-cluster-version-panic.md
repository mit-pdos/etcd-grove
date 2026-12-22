---
upstream: known
checked: 2026-12-22
links:
  - etcd-io/etcd#22574 issue open: this bug
  - etcd-io/etcd#22589 pr open: a fix (ErrClusterVersionUnavailable in Enable and Cancel)
  - etcd-io/etcd#22575 pr open: another fix
blocks-proof: yes
---

# etcdserver: `downgrade enable` or `downgrade cancel` crashes a member of a new cluster before the cluster version is set

A `Downgrade` request with action ENABLE or CANCEL, served by a member that does not know the
cluster version yet, dereferences a nil version and the member's process exits. A member serves
clients as soon as it is ready, which can be seconds before the leader has set the cluster version
of a new cluster: the leader first asks every member for its version, and one that does not answer
delays it. VALIDATE checks for this case and returns an error.

**Reproduction:** `TestDowngradeCancelBeforeClusterVersion` in
[`issues/etcd-downgrade-nil-cluster-version-panic/downgrade_nil_version_test.go`](etcd-downgrade-nil-cluster-version-panic/downgrade_nil_version_test.go),
copied into `tests/integration/embed` at
etcd-io/etcd@a859bf2eb4d58866d6f49ed07351cea9bfd41cc0 (2026-12-21, `main`), go1.27.5 linux/amd64:

```
$ (cd tests && go test ./integration/embed -run '^TestDowngradeCancelBeforeClusterVersion$' -count=1)
panic: runtime error: invalid memory address or nil pointer dereference
go.etcd.io/etcd/server/v3/etcdserver.(*EtcdServer).downgradeCancel(...)
	server/etcdserver/v3_server.go:1274 +0x22a
```

## Proof

yes: a client of a deployment may send either request at any time, so a workload that does crashes a
member. Fixed in our fork by commit `7231ab359` (upstream's pull request 22589 on `a6650bcb1`; not
pushed yet, and `etc/goose.py` does not pin it yet): `Manager.DowngradeValidate`, `downgradeEnable` and
`downgradeCancel` return `ErrClusterVersionUnavailable`. With it the test above passes. The proposed
`downgrade` workload (`examples/etcd/dist/client/downgrade.go`, mit-pdos/etcd-grove#102 item 10) needs
the fix: its `TestDowngradeVersionUnset` crashes at the old pin.
