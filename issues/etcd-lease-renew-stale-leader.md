---
upstream: none
checked: 2026-12-06
links:
  - etcd-io/etcd#15247 issue closed: related, not this bug (a stuck leader revoking leases)
  - etcd-io/etcd#16822 pr merged: related, added `ensureLeadership` (a linearizable-read leadership check) to the leader's own `LeaseRenew`, which the forwarded path skips
  - etcd-io/etcd#18428 pr merged: related, added `ensureLeadership`'s `isActive` shortcut (no read while the raft loop ticks), for #18069's CPU cost
  - etcd-io/etcd#14094 issue closed: related, renewing leases through raft
blocks-proof: yes
---

# etcdserver: a keep-alive acknowledged by a deposed leader is lost, and the lease expires before its TTL

When the leader and a follower stall (a slow disk blocking their raft loops) and the other members
elect a new leader, a keep-alive sent to the stalled follower after the election is forwarded to
the old leader, which renews the lease in its own lessor and acknowledges the lease's full TTL. The
new leader never sees the renewal and revokes the lease when the deadline it set at its election
passes: the lease's keys are deleted seconds before the TTL acknowledged to the client runs out.

**Expected:** after an acknowledged keep-alive the lease should live for the acknowledged TTL, as
`LeaseKeepAliveResponse.TTL` is "the new time-to-live for the lease"
([`rpc.proto`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/api/etcdserverpb/rpc.proto#L940)).

**Impact:** clusters of five or more members (two members stalled, a majority left to elect)
using leases, with the default configuration, when the leader's and a follower's disks stall at
the same time for longer than an election timeout; the client's keep-alive goes to the stalled
follower. Locks and elections built on the lease (`concurrency.Mutex`, `Election`) lose it while
the holder believes it holds it. Main and, by code reading, every release since keep-alives were
forwarded over the peer lease handler.

**Reproduction:** `TestLeaseRenewAcknowledgedByStaleLeader` in
[`issues/etcd-lease-renew-stale-leader/lease_renew_stale_leader_test.go`](etcd-lease-renew-stale-leader/lease_renew_stale_leader_test.go),
copied into `tests/e2e` at etcd-io/etcd@ba12fade988899cbf8e708feb38d23b0954f4587 (2026-12-04),
go1.27.3 linux/amd64, with `bin/etcd` built with gofail enabled (`gofail enable server/etcdserver/
server/lease server/lease/leasehttp`). Five members; the test stalls the raft loops of the leader
and one follower with the existing failpoint `raftBeforeSave` (`sleep("15s")`, standing for a slow
WAL write), waits until the other three elect a leader, and 8 s after the stall sends `KeepAliveOnce`
to the stalled follower. It then checks the key against `sendTime + TTL*(1-0.001)`, `sendTime` read
before the keep-alive was sent. It failed in 1 of 1 run at that commit and in 4 of 4 at the
etcd-grove fork's pin (upamanyus/etcd@a86c6b48653c1cf564f9a9fd4d58735bbbc34494).

```
$ go test ./e2e -run '^TestLeaseRenewAcknowledgedByStaleLeader$' -count=1 -v
    lease_renew_stale_leader_test.go:72: stall the raft loops of the leader TestLeaseRenewAcknowledgedByStaleLeader-test-0 and the follower TestLeaseRenewAcknowledgedByStaleLeader-test-1
    lease_renew_stale_leader_test.go:88: new leader elected after 1.617678135s
    lease_renew_stale_leader_test.go:101: keep-alive sent at +8.01424793s acknowledged with TTL 20; deadline Dec  6 15:58:14.087
    lease_renew_stale_leader_test.go:110: key lt/renew seen gone at Dec  6 15:58:08.830, 5.256826241s before its lease's deadline Dec  6 15:58:14.087
--- FAIL: TestLeaseRenewAcknowledgedByStaleLeader (38.31s)
FAIL
```

**Cause:** a follower's
[`LeaseRenew`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/v3_server.go#L538-L561)
forwards the keep-alive to the member it last saw as leader, a value only its raft loop updates.
That member's peer
[lease handler](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/lease/leasehttp/http.go#L78-L104)
calls `lessor.Renew` directly, which checks only that the lessor is primary
([`lessor.go#L396-L401`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/lease/lessor.go#L396-L401));
the lessor is demoted only when the raft loop processes the leadership change
([`server.go#L768`](https://github.com/etcd-io/etcd/blob/ba12fade988899cbf8e708feb38d23b0954f4587/server/etcdserver/server.go#L768)).
Unlike the leader's own `LeaseRenew`, the handler runs no `ensureLeadership`. The renewal lives only
in the deposed member's memory; the new leader's deadline for the lease was set when it was
elected (`Promote(ElectionTimeout)`), so the lease expires `TTL + election timeout` after the
election, whatever was acknowledged after it.

## Proof

yes: the lease-timing workload (etcd-grove#90, `examples/etcd/dist/leasetiming`) checks that a key
is present until `sendTime + TTL*(1-margin)` of its latest acknowledged keep-alive; this run breaks
that check under the clock assumption alone (no synchrony). No fork fix yet; the proof needs one
(etcd-grove#90 S4).

## Fix

Candidate fix in the etcd-grove fork, not upstream: branch `lease-fix3/2026-12-07` of upamanyus/etcd, `f8de9a71d41e613ca37224f17813a47add41aae7` (on `lease-fix2/2026-12-06`'s `102a12b5d8d9254e9b6a024a56790e6e87203e1a`, on the fork pin `a86c6b48653c1cf564f9a9fd4d58735bbbc34494`) (one change for the three stale-leader lease windows: `etcd-lease-revoke-stale-leader.md`, `etcd-lease-renew-stale-leader.md`, `etcd-lease-timetolive-stale-leader-not-found.md`; it supersedes `lease-fix/2026-12-06` and `lease-fix2/2026-12-06`). With it the three reproductions pass in every run, and the lease unit, integration and e2e tests pass.

The design: the lessor's primacy is decided by the log. A member that becomes the raft leader proposes a `LeasePrimary` entry naming itself (a claim, numbered by the count of `LeasePrimary` entries applied, its own included, and persisted with the member it names in the backend's meta key `leasePrimaryClaim`; a new `InternalRaftRequest` field); every member's lessor is primary exactly while the latest applied claim names it (promoted when it applies its own claim, by a new handover slack `LeasePromoteExtension`, no longer the election timeout; demoted when it applies another member's). It changes the raft log format (two new `InternalRaftRequest` fields, annotated 3.8) and adds a backend meta key, `leasePrimaryClaim` (the claim's number and member).

For this window: a primary acknowledges a renewal (local, or forwarded over the peer lease handler, which now calls the server's `leaseRenewAsPrimary`) only within δ of a confirmation of its claim: a loop on the primary reads the clock (c), then makes a linearizable read, and records (claim, c) if the claim is still the latest applied one; the window is checked after the refresh, by the monotonic clock. While primary, a renewal sets the expiry to the later of its current value and now + TTL (`Lease.refreshKeepLater`), so it never drops the extension the promotion gave (`TestLeaseRenewKeepsPromoteExtension`). The next claim commits after c, and the next primary's promotion extends every lease by D plus its TTL; δ = D·(1−ρ)/(1+ρ), with ρ the clock-drift bound (10%), so the extension covers every renewal acknowledged in the window. Cost: one linearizable read every δ/2 on the primary, none per renewal.

Alternative, ordered through the raft log (not implemented): a renewal proposes a raft entry tagged with the primary's claim and is acknowledged once applied under that claim (#14094's direction): no window and no clock bound, but a quorum WAL write per renewal, and log, WAL and snapshot growth with the keep-alive rate.

## Notes

The same handler serves the forwarded `TimeToLive`, with the same lack of a leadership check:
`etcd-lease-timetolive-stale-leader-not-found.md`. A whole-process pause (SIGSTOP of the leader,
keep-alive sent to it directly) reached the same window in none of 5 trials: on resume the old
leader learned of the new one before it served the keep-alive.
