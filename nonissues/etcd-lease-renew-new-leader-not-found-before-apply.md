---
upstream: none
checked: 2026-12-12
links: []
blocks-proof: no
---

# etcdserver: a new leader whose apply lags may answer a keep-alive "not found" for a lease granted in an earlier term

Upstream's lessor is promoted when the leader applies an empty entry (`applyEntryNormal`, `server.go:1995-2003` at
`a86c6b486`, the fork before its lease fixes, upstream's code for these functions), meant as "the leader's own no-op,
so every earlier entry is applied". Any empty entry promotes, an earlier term's no-op too. A member whose apply lags
its commit index across its election (`applied < n ≤ commit < g`, `n` the previous leader's no-op, `g` a
`LeaseGrant` committed and acknowledged in that term, which the new leader holds but has not yet learned committed)
applies `n` as leader, is promoted, and `LeaseRenew` (`v3_server.go:489-535`) then passes `ensureLeadership` (`:504`;
the `isActive` shortcut, `server.go:920`, reads nothing) and `waitAppliedIndex` (`:459-469`, which waits only for the
member's own commit index, `< g` until it commits an entry of its own term), and `lessor.Renew(g)` (`:529`) answers
`ErrLeaseNotFound` for a live lease. The forwarded path is the same (`leasehttp`'s handler, `http.go:84-92`, waits
for the same commit index).

**Why not an issue:** no test, found by code reading; it needs the apply loop to lag across an election and the
new leader's first commit to be delayed while that lag drains (a slow follower disk, a defragmentation), which no
test here reproduces. The pin (`8b012706e`) does not have it: its lessor is promoted only by applying the member's
own `LeasePrimary` claim (`lease_primary.go:81-102`), and a `Renew` that finds no lease re-checks after a fresh
linearizable read (`leaseRenewAsPrimary`, `lease_primary.go:260-266`), whose read index, at a leader, is taken only
after it has committed an entry of its term (raft `stepLeader`'s `MsgReadIndex`, `raft.go:1375`) and is applied
before the read returns (`read/read.go:133-137`).

## Proof

no: the pin's `leaseRenewAsPrimary` answers not-found only after a linearizable read past the grant's commit.

## Notes

The pin's claim ordering alone would not be enough: a member's claim proposed in an earlier term of its own, at an
index below a later term's grant, can be applied (and promote it) before the grant; the fresh read is what closes
the not-found answer.
