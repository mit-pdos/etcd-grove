---
upstream: none
checked: 2026-12-08
links:
  - etcd-io/etcd#6570 pr merged: related, made `Renew` of an expired lease wait for its revocation or the lessor's demotion (the wait this bug leaves unanswered)
blocks-proof: no
---

# lease: a keep-alive sent to a leader whose apply loop lags can go unanswered forever

A `LeaseKeepAlive` request sent to the leader for a lease that has just expired is never answered,
although the lease is alive and other clients keep renewing it. It happens when the leader's apply
loop lags behind its raft log while the member loses the leadership and wins it back: the member
then applies the empty entries of both its terms (and the other leader's) as the leader, one after
the other. The keep-alive stream stays blocked until the member loses the leadership again, the
lease is revoked, or the member stops; the client's keep-alive on that stream stops getting
answers.

**Expected:** a renewal of an expired lease should return once the leadership under which it
started waiting has been replaced, with an error the client retries on, as it does when the member
loses the leadership ("The expired lease might fail to be revoked if the primary changes. The caller
will retry on ErrNotPrimary.",
[`lessor.go#L421-L428`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/lease/lessor.go#L421-L428)).

**Impact:** liveness only; no lease is revoked early and no key is lost. It needs, on one member:
the apply loop lagging behind the raft log across a lost and regained leadership (a slow disk or a
heavy apply backlog), a lease expiring between the applications of the two empty entries (at least
the election timeout plus the lease's TTL apart), its revocation refused because the apply loop is
more than 5000 entries behind the commit index (`PriorityRequest`, which would let it through, is
off by default), and a keep-alive for that lease reaching the member in that window. The blocked
request then waits until the member stops leading, the lease is revoked (if nobody else renews it,
its next expiry, the election timeout plus its TTL later), or the member stops. Default
configuration otherwise; main.

**Reproduction:** `TestLeaseKeepAliveHangsAfterStaleEmptyEntry` in
[`issues/etcd-lease-promote-demotec-overwrite/lease_keepalive_promote_twice_test.go`](etcd-lease-promote-demotec-overwrite/lease_keepalive_promote_twice_test.go),
copied into `tests/e2e` at etcd-io/etcd@f061acd0902d489041448cdd19d71a345d27b9f5 (2026-10-08),
go1.27.3 linux/amd64, with `bin/etcd` built with gofail enabled (`gofail enable server/etcdserver/
server/lease`). Three members; the test slows member A's apply loop with the existing failpoint
`beforeApplyOneEntryNormal` (`sleep("5ms")` per entry, standing for a slow apply), writes 4000 keys
through member B (the leader), grants a lease of TTL 2 s, moves the leadership to A (A's empty entry
e1, not yet applied by A), writes 2000 keys, moves the leadership to B (B's empty entry e2) and back
to A, and writes 6000 keys. When A applies e1 (as the leader), 3.5 s later it sends one keep-alive
for the lease on a gRPC stream to A; when A applies e2, another client starts keeping the lease
alive through A. It failed in 4 of 4 runs: the keep-alive was still unanswered 30 s after A applied
e2, while the lease's TTL was 1 s and counting from renewals.

```
$ go test ./e2e -run '^TestLeaseKeepAliveHangsAfterStaleEmptyEntry$' -count=1 -v
    lease_keepalive_promote_twice_test.go:141: 21.658836695s: P1, A applied e1
    lease_keepalive_promote_twice_test.go:162: 25.16179879s: keep-alive sent to A, 3.502962205s after P1
    lease_keepalive_promote_twice_test.go:172: 32.484933379s: P2, A applied e2
    lease_keepalive_promote_twice_test.go:192: keep-alive to A still unanswered 30s after A's second promotion, while the lease is alive (TTL 1)
--- FAIL: TestLeaseKeepAliveHangsAfterStaleEmptyEntry (69.21s)
FAIL
```

**Cause:** the server promotes the lessor on every empty entry it applies while it leads
([`server.go#L1954-L1961`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/etcdserver/server.go#L1954-L1961))
and demotes it only when the raft loop sees the leadership lost
([`server.go#L765-L769`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/etcdserver/server.go#L765-L769)).
The raft loop does not wait for the apply loop, so a member that lost the leadership and won it back
before applying its old term's empty entry promotes the lessor twice with no demotion between.
`Renew` of an expired lease waits on the lease's revocation, the demotion channel it read, or the
lessor's stop
([`lessor.go#L396-L431`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/lease/lessor.go#L396-L431));
the second `Promote` replaces the demotion channel without closing it and extends every lease
([`lessor.go#L480-L484`](https://github.com/etcd-io/etcd/blob/f061acd0902d489041448cdd19d71a345d27b9f5/server/lease/lessor.go#L480-L484)),
so the lease is not found expired again and nothing closes either channel the renewal waits on.

## Proof

no: liveness only. The etcd-grove fork's lessor (primacy by log claims, etcd-grove#90) reaches the
same overwrite by applying two claims of its own in a row (a claim re-proposed after a timeout);
the fork carries the fix (`lease-fix11` of upamanyus/etcd, `73400ee059d1e1bb18cf6ad019fee2777eeb482d`),
which the safety proof does not need.

## Fix

`Promote` closes the demotion channel it replaces, as `Demote` does, so the waiting renewal returns
`ErrNotPrimary` and the server forwards it (`fix.patch`, three lines). With it the reproduction
passed in 4 of 4 runs at the same commit: the keep-alive was answered 7.05 s after A applied e2,
with `Unavailable: etcdserver: request timed out` (the forwarded renewal's request timeout, A's apply
loop still lagging), on which the client retries.

## Notes

Without the slow apply loop the gap between the two promotions is milliseconds and no lease expires
in it. With nobody else renewing the lease, the keep-alive is answered, by code reading, once the
lease, extended by the second promotion, expires and its revocation is applied (not found); the
test's second client, which keeps the lease alive, is what makes the wait unbounded.
