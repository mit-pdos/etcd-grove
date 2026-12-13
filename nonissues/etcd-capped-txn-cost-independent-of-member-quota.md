---
upstream: none
checked: 2026-12-10
links: []
blocks-proof: no
---
# apply: under a NOSPACE alarm, a transaction with a put is refused on every member, whatever the member's `--quota-backend-bytes`

Suspected (#89, gap G3): the capped applier refuses a `Txn` iff `a.q.Cost(r) > 0`, and a member started
with a negative `--quota-backend-bytes` has a `passthroughQuota` whose `Cost` is `0`
(`server/storage/quota.go:51`), while the `NOSPACE` alarm is cluster-wide (applied from the log on
every member). If the capped applier asked the member's own quota, such a member would apply a
transaction with a put that the others refuse (replica divergence), and in a cluster where every
member disables its quota, a client-activated `NOSPACE` alarm would refuse `Put` but apply the
equivalent `Txn`. It does not: `applierV3Capped.q` is a `serverstorage.BackendQuota` **value** that
`newApplierV3Capped` never sets (`server/etcdserver/apply/capped.go:24-31`), so `a.q.Cost(r)` is
`(*BackendQuota).Cost` on the zero quota (`quota.go:136-147`), which reads only the request: the
refusal is a function of the request alone, the same on every member and independent of the
member's quota configuration (`passthroughQuota` is used only below, by `quotaApplierV3`,
`uber_applier.go:65`, whose answer never changes what is written).

`Cost(txn) > 0` iff the transaction holds a put (in either branch, at any nesting depth): `costPut`
is at least `kvOverhead = 256` (`quota.go:149`), `costTxnReq`/`costTxn` add and take maxima of
non-negative terms (`quota.go:151-174`), and the sums cannot overflow: `costTxn(r)` is at most the
sum of `costPut` over every put of the tree, each put occupies at least 4 bytes of the encoded
request beside its key and value, so `Cost ≤ 65·L` for an encoded request of `L` bytes; `L` is at
most `MaxRequestBytes` (`v3_server.go:1132`, default 1.5 MiB, `embed/config.go:65`) and below 2^32
in any configuration (gRPC's 4-byte length prefix; `MaxRecvMsgSize`, `v3rpc/grpc.go:74`), so
`Cost < 2^39`, far from `int`'s range on the 64-bit platforms etcd runs on (`etcdmain/etcd.go:231-251`
refuses others unless `ETCD_UNSUPPORTED_ARCH` is set; on a 32-bit `int` the sum could wrap only for a
request above about 33 MB, which needs `--max-request-bytes` raised twenty-fold).

**Why not an issue:** checked by code reading and by a passing test:
`TestV3CappedTxnIndependentOfQuotaConfig` in [`v3_capped_quota_test.go`](etcd-capped-txn-cost-independent-of-member-quota/v3_capped_quota_test.go),
copied into `tests/integration`, three members with quotas `{-1, default, default}` and
`{-1, -1, -1}`, a client `Alarm(ACTIVATE, NOSPACE)` through the Maintenance API, then a `Put` and a
`Txn` with a put through each member: both refused with `ErrGRPCNoSpace` everywhere, and no member
stores the key (serializable reads after a linearizable one). PASS at the fork pin
upamanyus/etcd@ffcd2bf6e6f7cf975a8e4c9c9cf9dd24b2d55109 and at etcd-io/etcd@79f496b3bdcd88ef598ac682461e08e57c407243
(main, 2026-12-10), go1.27.3.

## Proof

no: the proof already models it: `apply.applierV3Capped.Txn.wp_proof` calls
`storage.BackendQuota.Cost.spec` (the receiver's fields unused), not the member's `isQuota`; the
`Cost > 0 ⇔ put` fact (step 2's `costNZ`, `/shared/tmp/etcd-grove-d4/i89/QUOTA-REFRESH.md`) needs a
bound on the request's size (`Cost < 2^63`), which the request-size limits above give.

## Notes

`maxTxnOps` alone does not bound the cost: `checkTxnRequest` (`v3rpc/key.go:202-227`) limits each level's width and
passes a nested transaction the remaining budget, so at the default 128 it admits about 42 levels of width-3 nesting, a
cost of about 2^75.6 by op count alone; the bound above is the request's encoded size (`MaxRequestBytes`), which the proof
uses (step 2/3, coordinator-E #89 7595844611).


A client may activate `NOSPACE` itself (`maintenanceServer.Alarm`, `v3rpc/maintenance.go:258`; with
auth on, `authMaintenanceServer.Alarm` requires admin for anything but `GET`, `:366-377`; applied by
`applierV3backend.Alarm`, `apply/backend.go:115-124`); etcd's own `TestV3AlarmDeactivate` does.
