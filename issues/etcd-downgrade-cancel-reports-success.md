---
upstream: none
checked: 2026-12-22
links:
  - etcd-io/etcd#22574 issue open: related, a crash in the same handler; it says that this one will be filed separately
  - etcd-io/etcd#19244 pr closed: related, the end-to-end tests of cancellation
blocks-proof: no
---

# etcdserver: `downgrade cancel` reports success when the downgrade was not cancelled

`etcdctl downgrade cancel` (the `Maintenance.Downgrade` RPC with action CANCEL) returns success
whatever happened: when the member cannot reach a quorum, when the leader changes during the
request, and when there is no downgrade to cancel. In the first two cases the downgrade stays
enabled, and the cluster goes on to lower its cluster version and storage version although the
operator was told that it was cancelled.

**Expected:** a cancellation that did not take effect should return its error, as `downgrade
validate` and `downgrade enable` do; with no downgrade in progress, `etcdserver: no inflight
downgrade job`, the error the API defines for it (`rpctypes.ErrNoInflightDowngrade`), which no
client can receive today.

**Impact:** an operator who cancels a downgrade (an experimental feature in v3.6) while the cluster
has no quorum, with a request timeout longer than the server's (7s with the default election
timeout; `etcdctl`'s default is 5s), or during a leader change, with any timeout.

**Reproduction:** `TestDowngradeCancelWithoutQuorum` in
[`issues/etcd-downgrade-cancel-reports-success/downgrade_cancel_no_quorum_test.go`](etcd-downgrade-cancel-reports-success/downgrade_cancel_no_quorum_test.go),
copied into `tests/integration` at etcd-io/etcd@a859bf2eb4d58866d6f49ed07351cea9bfd41cc0
(2026-12-21, `main`), go1.27.5 linux/amd64; it failed in 3 runs of 3:

```
$ (cd tests && go test ./integration -run '^TestDowngradeCancelWithoutQuorum$' -count=1)
        	Error:      	Should be false
        	Messages:   	cancel returned no error, but the downgrade to 3.7.0 is still enabled
--- FAIL: TestDowngradeCancelWithoutQuorum (5.64s)
```

**Cause:** [`downgradeCancel`](https://github.com/etcd-io/etcd/blob/a859bf2eb4d58866d6f49ed07351cea9bfd41cc0/server/etcdserver/v3_server.go#L1269-L1276)
logs the error of `Manager.DowngradeCancel` and returns a response with a nil error.
[`Manager.DowngradeCancel`](https://github.com/etcd-io/etcd/blob/a859bf2eb4d58866d6f49ed07351cea9bfd41cc0/server/etcdserver/version/version.go)
fails when its linearizable read or its raft request fails, and with `ErrNoInflightDowngrade`.

## Proof

no: no top-level workload relies on it. "No downgrade is pending after a successful cancel" is false,
so the proposed `downgrade` workload (mit-pdos/etcd-grove#102 item 10) does not check it.

## Fix

Not written: return the error, as `downgradeEnable` does. etcd's end-to-end tests already accept `no
inflight downgrade job` from a cancel (`DowngradeCancel` in `tests/framework/e2e/downgrade.go`).

## Notes

Found by reading; the leader-change case is not tested. GitHub's issue search ("downgrade cancel",
"downgrade cancel reports success", "ErrNoInflightDowngrade") found no report of it.
