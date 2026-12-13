---
upstream: none
checked: 2026-12-06
links:
  - etcd-io/etcd#15247 issue closed: related, not this bug (a stuck leader revoking leases)
blocks-proof: yes
---

# etcdserver: a deposed leader reports a just-granted lease as not found

When the leader stalls (a slow disk blocking its raft loop) and the other members elect a new
leader, `TimeToLive` sent to the old leader still answers from its own lessor as if it led: a lease
granted through the new leader a moment earlier is reported as not found (`TTL -1`, `GrantedTTL 0`),
while the new leader reports its full TTL. A client that takes "not found" to mean that the lease
and its keys are gone (a leasing cache, a lock holder deciding it lost the lock) acts on a lease
that is alive.

**Expected:** `TimeToLive` should not report a granted, unexpired lease as not found; its reply
says the lease "will expire in under TTL+1 seconds"
([`rpc.proto`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/api/etcdserverpb/rpc.proto#L958)),
and a linearizable answer is what `TimeToLive`'s leader path claims by waiting for the applied index.

**Impact:** clusters of three or more members using `TimeToLive`, with the default configuration,
when the leader's raft loop stalls for longer than an election timeout (a slow `fdatasync`) and a
client asks the stalled member. The same answer comes from a member stalled before it learned of
the election (its forwarded `TimeToLive` reaches the old leader's peer handler, which looks the
lease up the same way). Main and, by code reading, earlier releases.

**Reproduction:** `TestLeaseTimeToLiveNotFoundAtStaleLeader` in
[`issues/etcd-lease-timetolive-stale-leader-not-found/lease_ttl_stale_leader_test.go`](etcd-lease-timetolive-stale-leader-not-found/lease_ttl_stale_leader_test.go),
copied into `tests/e2e` at etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587 (2026-12-04),
go1.27.3 linux/amd64, with `bin/etcd` built with gofail enabled (`gofail enable server/etcdserver/
server/lease server/lease/leasehttp`). Three members; the test stalls the leader's raft loop with
the existing failpoint `raftBeforeSave` (`sleep("10s")`, standing for a slow WAL write), waits for
the other two to elect a leader, grants a lease of TTL 20 s through them and asks the stalled member
for its `TimeToLive`. It failed in 1 of 1 run at that commit and in 4 of 4 at the etcd-grove fork's
pin (upamanyus/etcd@a86c6b48653c1cf564f9a9fd4d58735bbbc34494).

```
$ go test ./e2e -run '^TestLeaseTimeToLiveNotFoundAtStaleLeader$' -count=1 -v
    lease_ttl_stale_leader_test.go:76: new leader elected after 1.051568102s
    lease_ttl_stale_leader_test.go:82: lease 5758a24c13e91704 granted with TTL 20; deadline Dec  6 15:58:44.282
    lease_ttl_stale_leader_test.go:91: TimeToLive at the stalled member: TTL -1, GrantedTTL 0; at the new leader: TTL 19, GrantedTTL 20
    lease_ttl_stale_leader_test.go:94: granted lease 5758a24c13e91704 reported as not found at Dec  6 15:58:24.304, 19.978575191s before its deadline Dec  6 15:58:44.282
--- FAIL: TestLeaseTimeToLiveNotFoundAtStaleLeader (12.49s)
FAIL
```

**Cause:** [`leaseTimeToLive`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/v3_server.go#L637-L672)
serves the request locally when `isLeader()`, a value only the raft loop updates, waits for the
member's own commit index to be applied (which a member cut off from the new leader already has),
and returns `ErrLeaseNotFound` when its lessor has no such lease
([L646-L649](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/v3_server.go#L646-L649)),
before the `Demoted()` check that guards the found case; and the lessor is demoted only when the
raft loop processes the election. Nothing asks a quorum whether this member still leads.

## Proof

yes: the lease-timing workload (etcd-grove#90, `examples/etcd/dist/leasetiming`) treats
`GrantedTTL 0` as "seen gone" and checks it is never seen before the lease's deadline; this run
breaks that check under the clock assumption alone. No fork fix yet; the proof needs one
(etcd-grove#90 S4).

## Fix

Candidate fix in the etcd-grove fork, not upstream: branch `lease-fix3/2026-12-07` of upamanyus/etcd, `f8de9a71d41e613ca37224f17813a47add41aae7` (on `lease-fix2/2026-12-06`'s `102a12b5d8d9254e9b6a024a56790e6e87203e1a`, on the fork pin `a86c6b48653c1cf564f9a9fd4d58735bbbc34494`) (one change for the three stale-leader lease windows: `etcd-lease-revoke-stale-leader.md`, `etcd-lease-renew-stale-leader.md`, `etcd-lease-timetolive-stale-leader-not-found.md`; it supersedes `lease-fix/2026-12-06` and `lease-fix2/2026-12-06`). With it the three reproductions pass in every run, and the lease unit, integration and e2e tests pass.

The design: the lessor's primacy is decided by the log. A member that becomes the raft leader proposes a `LeasePrimary` entry naming itself (a claim, numbered by the count of `LeasePrimary` entries applied, its own included, and persisted with the member it names in the backend's meta key `leasePrimaryClaim`; a new `InternalRaftRequest` field); every member's lessor is primary exactly while the latest applied claim names it (promoted when it applies its own claim, by a new handover slack `LeasePromoteExtension`, no longer the election timeout; demoted when it applies another member's). It changes the raft log format (two new `InternalRaftRequest` fields, annotated 3.8) and adds a backend meta key, `leasePrimaryClaim` (the claim's number and member).

For this window: `TimeToLive` (local, or forwarded over the peer lease handler, which now calls the server's `leaseTimeToLiveAsPrimary`) answers a found lease only within δ of a confirmation of the primary's claim, and "not found" only after a fresh linearizable read (the clock read before it), and the lookup after it. A deposed primary's confirmations stop, and its fresh read fails. This also covers the new-leader variant in the Notes: the fresh read waits for every entry up to the read index to be applied, and raft defers a new leader's ReadIndex until its term's first entry commits.

## Notes

A second path to the same arm was suggested by code reading and is not reproduced: a new leader
whose commit index lags the true one until its term's first entry commits, answering not found for
a lease the old leader granted and acknowledged. Reaching it needs a follower that has the grant's
entry but not the commit index covering it, which the old leader sends right after it commits;
the harness has no message-level control to drop that one message.
