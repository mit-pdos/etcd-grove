---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: yes
---

# lease: a lease whose expiry passes 2157 expires by the wall clock, early after a forward clock step

`Grant` accepts TTLs up to `MaxLeaseTTL` = 9·10⁹ s (285 years). A lease whose expiry `now + TTL` falls
after 2157-03-16T12:56:32Z gets an expiry with no monotonic clock reading, so its remaining time and its
revocation follow the wall clock. Stepping the wall clock forward by Δ (NTP, an administrator) then
revokes the lease Δ before its TTL has elapsed. A lease that expires earlier keeps its monotonic reading
and is unaffected. The threshold is `TTL > 5907646592 − now` (Unix seconds), about 4.11·10⁹ s
(130.3 years) on 2026-12-08, and it shrinks by one second per second: a 30-year TTL reaches it from 2127.

**Why not an issue:** only TTLs above about 130 years reach it today. The test calls the lessor directly
and makes the stepped clock reading through `unsafe`, because the lessor reads `time.Now()` and has no
clock to inject (a comment at `lessor.go:144` leaves a clockwork clock for later).

## Proof

yes: the lease-timing proof's expiry floor ("never `Expired` before its TTL") fails for these leases,
because their `Expired` follows the wall clock, which the clock model does not tie to real time. The
fork caps `MaxLeaseTTL` at 30 years (`lease-fix12`), below which every expiry keeps its monotonic
reading while the wall clock is before 2125 (the clock model's bound, `wallLimitSec`).

## Notes

- **Reproduction:** `TestLeaseExpiryKeepsMonotonicReading` and `TestLeaseRemainingIgnoresWallStep` in
  [`etcd-lease-ttl-past-2157-wall-clock-expiry/lease_ttl_window_test.go`](etcd-lease-ttl-past-2157-wall-clock-expiry/lease_ttl_window_test.go),
  copied into `server/lease` at etcd-io/etcd@f061acd09 (2026-12-08), go1.27.3; both fail, 3/3 runs:

  ```
  $ go test ./server/lease -run 'TestLeaseExpiryKeepsMonotonicReading|TestLeaseRemainingIgnoresWallStep' -v
      lease_ttl_window_test.go:94: ttl 3600 s (0.0 years): expiry 2026-12-08 10:35:47.773270135 +0000 UTC m=+3600.005182679
      lease_ttl_window_test.go:94: ttl 4111010445 s (130.3 years): expiry 2157-03-17 12:56:32.773377166 +0000 UTC
      lease_ttl_window_test.go:96: lease 2 (ttl 4111010445 s) was granted with an expiry without a monotonic reading: 2157-03-17 12:56:32.773377166 +0000 UTC
  --- FAIL: TestLeaseExpiryKeepsMonotonicReading (0.00s)
      lease_ttl_window_test.go:131: ttl 3600 s: remaining 59m59.99997668s, after a 720h0m0s wall step 59m59.99997668s (lost 0s)
      lease_ttl_window_test.go:131: ttl 4111010445 s: remaining 1141947h20m44.999967929s, after a 720h0m0s wall step 1141227h20m44.999967929s (lost 720h0m0s)
      lease_ttl_window_test.go:133: lease 2 (ttl 4111010445 s): a 720h0m0s wall-clock step shortened its remaining time from 1141947h20m44.999967929s to 1141227h20m44.999967929s: it is revoked 720h0m0s before its TTL elapses
  --- FAIL: TestLeaseRemainingIgnoresWallStep (0.00s)
  ```

  The second test applies the lessor's own computation, `expiry.Sub(now)` (`Remaining` is
  `time.Until(expiry)`), to a reading taken just after a 30-day forward wall step: the same monotonic
  reading with the wall clock 30 days later. A step past the window's end cannot be shown this way,
  because a reading after 2157 has no monotonic part either.
- **Cause:** `refresh` sets `expiry = time.Now().Add(extend + TTL)` (`server/lease/lease.go:85` at
  f061acd09). Go's `Time.Add` keeps the monotonic reading only while the result's wall seconds since
  1885 fit 33 bits (go1.27.3 `time.go:192-203`, `addSec`; past them it calls `stripMono`). Without the
  reading, `Remaining`/`expired` (`lease.go:51-53, 117-124`) and the expiry notifier's
  `now.Before(item.time)` (`lessor.go:713-714`) compare wall clocks. A second source is the monotonic
  sum overflowing (`time.go:1182-1186`), which needs about 7 years of process uptime with a 9·10⁹ s TTL.
- **The fork's fix** (upamanyus/etcd, base `84bbc6b`): `lease-fix12-test-before` (`f7d5bee`, the test, fails),
  `lease-fix12` (`b4fcf0f`, `MaxLeaseTTL` = 946080000 s, 30 years of 365 days, through the existing
  `ErrLeaseTTLTooLarge`), `lease-fix12-test` (`7bc7e42`, both, passes). The cap: with the wall clock before
  2125-01-01 (Unix 4891363200), any TTL below 5907646592 − 4891363200 = 1016283392 s (32.2 years) keeps
  `now + TTL` inside the window; 30 years leaves 2.2 years for `Promote`'s extension.
