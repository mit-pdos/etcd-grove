---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# membership: TrimClusterFromBackend is never called; the cluster bucket follows the log under crashes

`membershipBackend.TrimClusterFromBackend`
([`schema/membership.go#L65`](https://github.com/etcd-io/etcd/blob/948fbeb5d483a3ec6d664658ee88adf18665bb89/server/storage/schema/membership.go#L65)) has no caller in etcd (pin or
main: `git grep`); nothing deletes the `cluster` bucket at boot. Its only writers are
`MustSaveClusterVersionToBackend` and `MustSaveDowngradeToBackend` (one lock section each, applied
from `ClusterVersionSet`/`DowngradeInfoSet` entries) and the boot-time bucket creation.

**Why not an issue:** no misbehavior. Tested (`clusterbucket_test.go`, pin and main): a single member
enables a downgrade to 3.7 (DowngradeInfoSet, then the leader's ClusterVersionSet 3.7), crashing after
each of the next commits; in every crash state the `cluster` bucket equals the log's last
ClusterVersionSet/DowngradeInfoSet at or below the stored consistent index, and the member restarts.

## Proof

no: the law's `cluster` clause has no boot-trim case to cover.
