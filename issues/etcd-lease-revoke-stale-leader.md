---
upstream: known
checked: 2026-12-06
links:
  - etcd-io/etcd#22714 issue open: the same remnant, reported upstream with a different trigger (a partitioned leader, and revocations queued behind the `maxPendingRevokes` semaphore, proposed after it became a follower and forwarded)
  - etcd-io/etcd#22850 pr open: related, confirms leadership with the cluster before revoking expired leases
  - etcd-io/etcd#22730 pr open: related, skips expiry revokes proposed by a deposed leader
  - etcd-io/etcd#15247 issue closed: this bug's first form (a stuck leader revokes every lease)
  - etcd-io/etcd#16822 pr merged: added `ensureLeadership`, a linearizable-read leadership check, before revoking expired leases (backports #17425, #17465)
  - etcd-io/etcd#18428 pr merged: added `ensureLeadership`'s `isActive` shortcut (no read while the raft loop ticks), for #18069's CPU cost, which reopened this class
  - etcd-io/etcd#18069 issue closed: related, the leader's CPU cost that #18428 addressed
  - etcd-io/etcd#16285 pr closed: not merged, disabling proposal forwarding for lease revocations
  - etcd-io/raft#73 issue open: related, a message-level way to disable proposal forwarding
blocks-proof: yes
---

# etcdserver: a leader that resumes after a stall revokes leases the client renewed through the new leader

A leader that stalls (a paused process, a long GC or scheduling pause, a VM pause) for longer
than its leases' TTL resumes believing it is still the leader, finds the leases expired on its
own clock and proposes their revocation. A new leader was elected in the meantime and the client
kept the leases alive through it, but the revocations are forwarded to the new leader and commit:
the keys of leases renewed a second earlier are deleted, seconds before the TTL the client was
granted runs out. The client never talks to the stalled member.

**Expected:** a lease that the current leader renewed a second ago should not be revoked before
its TTL runs out, as `LeaseKeepAliveResponse.TTL` is "the new time-to-live for the lease"
([`rpc.proto`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/api/etcdserverpb/rpc.proto#L940))
and etcd-io/etcd#16822 meant to stop old leaders from revoking leases. Reported upstream as
etcd-io/etcd#22714, with a different trigger (a partition, and revocations queued behind the
`maxPendingRevokes` semaphore).

**Impact:** any cluster of three or more members using leases (locks, elections, Kubernetes'
leases and events) whose leader pauses for longer than a lease's TTL, with the default
configuration. Every lease that expired on the old leader's clock during the pause is revoked,
whatever the new leader and the client did. The releases with etcd-io/etcd#18428 (`isActive`),
and main.

**Reproduction:** `TestLeaseRevokedByStaleLeaderAfterRenewal` in
[`issues/etcd-lease-revoke-stale-leader/lease_revoke_stale_leader_test.go`](etcd-lease-revoke-stale-leader/lease_revoke_stale_leader_test.go),
copied into `tests/e2e` at etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587 (2026-12-04),
go1.27.3 linux/amd64, with `bin/etcd` and `bin/etcdctl` built from the same commit. Three members;
the client (on the two followers only) grants 40 leases of TTL 5 s with a key each and renews every
lease every second; the test SIGSTOPs the leader for 8 s, then SIGCONTs it. Each key is checked
against `sendTime + TTL*(1-0.001)` of its latest acknowledged renewal, `sendTime` read before the
renewal was sent. It failed in 3 of 5 runs at that commit and in 6 of 7 at the etcd-grove fork's
pin (upamanyus/etcd@a86c6b48653c1cf564f9a9fd4d58735bbbc34494); when it fails, the keys disappear
within milliseconds of the SIGCONT.

```
$ go test ./e2e -run '^TestLeaseRevokedByStaleLeaderAfterRenewal$' -count=1 -v
    lease_revoke_stale_leader_test.go:179: SIGSTOP the leader TestLeaseRevokedByStaleLeaderAfterRenewal-test-0 for 8s
    lease_revoke_stale_leader_test.go:182: SIGCONT TestLeaseRevokedByStaleLeaderAfterRenewal-test-0
    lease_revoke_stale_leader_test.go:189: key lt/38 seen gone at Dec  6 15:58:51.184, 3.002558543s before its lease's deadline Dec  6 15:58:54.187
    lease_revoke_stale_leader_test.go:189: key lt/3 seen gone at Dec  6 15:58:51.184, 4.004604337s before its lease's deadline Dec  6 15:58:55.189
    ...
    lease_revoke_stale_leader_test.go:193: 40 of 40 keys were deleted before their leases' deadlines
--- FAIL: TestLeaseRevokedByStaleLeaderAfterRenewal (29.03s)
FAIL
```

**Cause:** the lessor keeps its expiry deadlines while its member believes it leads. On resume,
before the raft loop processes the new leader's messages, it finds the leases expired and hands
them to
[`revokeExpiredLeases`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/server.go#L854-L902).
That function checks
[`ensureLeadership`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/server.go#L911-L940)
once, which returns true without asking anyone whenever the raft loop ticked in the last three
ticks
([`isActive`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/server.go#L904-L909)):
after a pause the loop ticks again at once, so the check passes (as the reproduction shows).
etcd-io/etcd#16822 made this check a linearizable read; etcd-io/etcd#18428 added the `isActive`
shortcut, for etcd-io/etcd#18069's CPU cost, which reopened the window. The `LeaseRevoke` proposals then go through
`raftRequest`, and by then the member is a follower: raft forwards them to the new leader, which
commits them like any client revoke. A revocation the old leader appends while it still leads
is lost, but holds one of the `maxPendingRevokes` (16) slots until it times out, and the
revocations queued behind it are proposed later, as a follower, and forwarded too.

## Proof

yes: the lease-timing workload (etcd-grove#90, `examples/etcd/dist/leasetiming`) checks that a key
is present until `sendTime + TTL*(1-margin)` of its latest renewal; this run breaks that check under
the clock assumption alone (no synchrony). No fork fix yet; the proof needs one (etcd-grove#90 S4).

## Fix

Candidate fix in the etcd-grove fork, not upstream: branch `lease-fix3/2026-12-07` of upamanyus/etcd, `f8de9a71d41e613ca37224f17813a47add41aae7` (on `lease-fix2/2026-12-06`'s `102a12b5d8d9254e9b6a024a56790e6e87203e1a`, on the fork pin `a86c6b48653c1cf564f9a9fd4d58735bbbc34494`) (one change for the three stale-leader lease windows: `etcd-lease-revoke-stale-leader.md`, `etcd-lease-renew-stale-leader.md`, `etcd-lease-timetolive-stale-leader-not-found.md`; it supersedes `lease-fix/2026-12-06` and `lease-fix2/2026-12-06`). With it the three reproductions pass in every run, and the lease unit, integration and e2e tests pass.

The design: the lessor's primacy is decided by the log. A member that becomes the raft leader proposes a `LeasePrimary` entry naming itself (a claim, numbered by the count of `LeasePrimary` entries applied, its own included, and persisted with the member it names in the backend's meta key `leasePrimaryClaim`; a new `InternalRaftRequest` field); every member's lessor is primary exactly while the latest applied claim names it (promoted when it applies its own claim, by a new handover slack `LeasePromoteExtension`, no longer the election timeout; demoted when it applies another member's). It changes the raft log format (two new `InternalRaftRequest` fields, annotated 3.8) and adds a backend meta key, `leasePrimaryClaim` (the claim's number and member).

For this window: a revocation of an expired lease carries the claim under which its lessor found the lease expired (`lease_revoke_claim`), and every member skips it at apply unless that claim is still the latest applied one. Forwarding is harmless: a revocation that commits is applied before any later claim, so before the next primary's promotion and before any renewal that primary acknowledges (ordered through the raft log). `lessor.Renew` also re-checks expiry under the lessor's lock, so a lease that the revoke loop saw expired is not renewed after it under the same claim. This is #16822's goal (no revocation by an old leader) made independent of timing; #22730 (skip revokes proposed by a deposed leader) is the nearest open upstream proposal.

## Notes

A pause of the process is the simplest way to stall a member; a slow `fdatasync` that blocks the
raft loop does not reproduce it, because the loop then stops ticking and `ensureLeadership` falls
back to a linearizable read, which fails. The test needs no failpoint.
