---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# lease: after a wall-clock step, `Promote` can set a lease's expiry seconds below its extended value, through a lease with a very long TTL

When a newly promoted lessor holds at least `leaseRevokeRate` (1000) leases, `Promote` sorts them by `Remaining()`
and spreads the expiries of crowded windows (`server/lease/lessor.go`, the pile-up loop). A lease whose expiry lost
Go's monotonic clock reading (its TTL long enough that `now + extend + TTL` falls past 2157-03-16, Go's limit for
keeping the reading, or wraps the monotonic value) is compared by the wall clock. If the wall clock is stepped during
`Promote`, such a lease can read a remaining time below the window's base while sitting after it in the sorted order.
The loop then widens the window by the difference, and the next ordinary lease in that window gets a negative delay:
its expiry is set earlier than the `now + extend + TTL` the first loop gave it, by about the step (5 s in the example
under Notes).

**Why not an issue:** found by code reading, with no test. It needs a lease with a TTL of more than about 131 years
(upstream's `MaxLeaseTTL` is 9,000,000,000 s, 285 years) and a wall-clock step during `Promote` larger than the
difference between that TTL and the base lease's (a year at least, with a base lease of a 130-year TTL; a century
with short-TTL leases); or decades of process uptime. Not a configuration etcd
meets in practice.

## Proof

no: our deployments' leases are granted under the fork's TTL cap (946,080,000 s, lease-fix12), so every lease keeps
its monotonic reading under the clock assumption S3 and the case does not arise. But the expiry floor cannot be
stated per lease (r9's "locality lemma", `notes/lease-stage-b.md` r11, `notes/specs-only/ledger.md` 2026-12-08): it
needs a condition on every lease of the lessor, or on the wall clock (`LessorTime.lean`'s
`pile_locality_counterexample` has the arithmetic).

## Notes

- **The example.** Target 750 (rate 1000). The window's base reads `bw = 10 s`; the long-TTL lease `p`, 751st of the
  window, reads `5 s` after the step: `delay_p = 10^9·751/750 − (5 s − 10 s) = 6.0013 s`, so `nextWindow = 16.0013 s`.
  The next lease `l` reads `16 s`, within the window, 752nd: `delay_l = 10^9·752/750 − (16 s − 10 s) = −4.997 s`.
- **Where the order comes from.** `Less` compares `Remaining()` values; for a lease without a monotonic reading
  `time.Until` is `expiry.Sub(Now())` on the wall clock, so its value moves with the wall clock between the sort and
  the loop (and between the sort's own calls).
- Same code at the fork `upamanyus/etcd` (`lease-fix10-11-12`), with `addDurationSat` and the integer
  `promoteDelay`.
