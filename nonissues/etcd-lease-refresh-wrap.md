---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# lease: `Promote` wraps a lease's new expiry into the past when the extension plus TTL exceed 292 years

`Promote` (and the pile-up spreading inside it) sets each lease's expiry to now plus
`delay + extend + TTL·time.Second`. That sum is an int64 count of nanoseconds, and it wraps past
`math.MaxInt64` (292 years). The leases affected are those whose TTL is within 7.1 years of
`MaxLeaseTTL` (9·10⁹ s, 285 years). When the sum wraps, the expiry lands 292 years in the past, so the
lessor revokes the lease at once instead of keeping it for centuries. The pile-up `delay` is computed
with float64 (`lessor.go:507-511`), and past about 6.9·10¹² leases in one window it converts an
out-of-range float, which Go leaves implementation-dependent (`math.MinInt64` on amd64).

**Why not an issue:** reachable only at sizes etcd does not run at, so it is not a guarantee etcd
makes. Upstream's extension is `ElectionTimeout()`, which is at most 50 s (`maxElectionMs`), so
`extend + TTL` cannot wrap. Only the pile-up delay can push the sum past the limit: at the default rate
of 1000 revocations per second, that takes about 1.7·10¹¹ leases expiring in one window, each with a
TTL above 278 years. A Go test shows the wrap only through an internal configuration: an 8-year
extension, or a revoke rate of 4 with a 7.1-year extension (`leaseRevokeRate` is unexported, and
`Promote`'s extension is not a configurable value upstream).

**Shown:** `TestPromoteRefreshNoWrap` and `TestPromotePileupNoWrap` (`server/lease/promote_wrap_test.go`
on fork `upamanyus/etcd` branch `lease-fix10-test-before`, `e9306f5`), copied unchanged into
`server/lease` at etcd-io/etcd@f061acd09, go1.27.3. Both fail on 3/3 runs:

```
$ go test ./server/lease -run NoWrap
--- FAIL: TestPromoteRefreshNoWrap (0.00s)
    promote_wrap_test.go:73: lease 1: Remaining() = -2554015h34m33.709553586s after Promote(70080h0m0s) with TTL 9000000000s, want at least 70080h0m0s (the expiry wrapped)
    promote_wrap_test.go:73: a lease is expired right after Promote(70080h0m0s)
--- FAIL: TestPromotePileupNoWrap (0.00s)
    promote_wrap_test.go:96: lease 3: Remaining() = -2562047h47m16.521444486s after Promote(62047h47m15.854775807s) with TTL 9000000000s, want at least 62047h47m15.854775807s (the expiry wrapped)
    promote_wrap_test.go:96: a lease is expired right after Promote(62047h47m15.854775807s)
FAIL
```

**Cause:** `Lease.refresh` (`server/lease/lease.go:84-85` at f061acd09) computes
`extend + time.Duration(l.getRemainingTTL())*time.Second`, and `Promote`'s pile-up loop passes it
`delay + extend` (`lessor.go:512`). These are plain int64 sums. `time.Time.Add` itself does not wrap: it
carries whole seconds into the wall clock, saturates at ±(2^63−1) s, and drops the monotonic reading
when that reading would overflow. The wrapped Duration it receives is already negative.

## Proof

no: the fork fixes it. `lease-fix10` (`upamanyus/etcd`, `f3380c9`) saturates both sums and the delay,
so an overflowing sum gives a duration of `math.MaxInt64` (292 years) instead of a negative one. The
fork's `Promote` also takes a configurable `LeasePromoteExtension`, which upstream does not have.
Without the fix, an extension above 7.1 years would reach the wrap.

## Notes

- The fork's integer `promoteDelay` replaced the float form for the proof
  (`notes/lease-fix10-int-delay.md`). It wrapped too, past `e/t = 9223372036`; it now saturates upward
  (`TestPromoteDelayNoWrap`).
- Not reported upstream.
