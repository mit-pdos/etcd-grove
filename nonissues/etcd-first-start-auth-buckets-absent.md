---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# etcdserver: a crash during the first start leaves the backend without auth buckets

A new member killed after `lessor.initAndRecover`'s commit and before `NewAuthStore`'s commit, at its
first start, leaves a backend with `lease` (and, one commit later, `key`) but no `auth`,
`authUsers`, `authRoles` or `alarm` buckets, and no consistent index. The restart's `NewAuthStore`
creates them and writes auth revision 1, as at a first start
([`auth/store.go#L960-L989`](https://github.com/etcd-io/etcd/blob/948fbeb5d483a3ec6d664658ee88adf18665bb89/server/auth/store.go#L960)).

**Why not an issue:** the state is rebuilt. Tested (`firstboot_cluster_test.go`, both crash points, pin
and main): in a 3-member cluster the crashed member restarts, catches up, reports auth enabled at the
same revision, and after a clean stop its auth, lease, alarm, members, members_removed and cluster
buckets hold the same bytes as a peer's. A single-member cluster does not come back from this window,
but for a reason that is not about auth: it restarts with no voters, as from any crash before its first
WAL save (`firstboot_test.go`, commits 0-3 all stuck; the known finding
`issues/etcd-restart-before-first-save-no-voters.md`, on branches d6-*/2026-12-08).

## Proof

no: an image law at consistent index 0 must allow the auth buckets (and `alarm`) to be absent, or say
that `NewAuthStore` recreates them; nothing observable differs once the member is up.
