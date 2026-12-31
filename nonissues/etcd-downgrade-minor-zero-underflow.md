---
upstream: none
checked: 2026-12-22
links:
blocks-proof: no
---

# etcdserver: while the cluster version is 3.0, a downgrade to 3.18446744073709551615 is accepted

`allowedDowngradeVersion` computes the one version a cluster may be downgraded to as the minor
version minus one, in `uint64`. At cluster version 3.0, which a new cluster has until the leader
knows every member's version, that is 3.18446744073709551615, and `etcdctl downgrade enable` of it
passes the check. The leader's version monitor then refuses the target on every tick ("invalid
downgrade target"), so the cluster version stays at 3.0 until the downgrade is cancelled.

**Why not an issue:** no test, found by code reading; no operator asks for that version, and a cancel
undoes it. No other version is accepted at 3.0.

## Proof

no: the proposed `downgrade` workload (mit-pdos/etcd-grove#102 item 10) asks for 3.6, 3.7 and 3.8 only.

## Notes

At etcd `a859bf2eb`: `server/etcdserver/version/downgrade.go` (`allowedDowngradeVersion`),
`version.go` (`DowngradeValidate`), `monitor.go` (`decideClusterVersion`). GitHub's issue search
("downgrade") found nothing on it.
