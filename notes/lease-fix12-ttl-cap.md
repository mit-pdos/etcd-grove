# lease-fix12: cap `MaxLeaseTTL` at 30 years (etcd-grove#90, N4)

Ruling: coordinator-E, #90 7512523125 (N4 (a), conditional on demonstrating the defect). Demonstrated.
Approved by Upamanyu "for now" (#90 7523129542): it can be revisited, so the fork change stays self-contained
(the alternative: etcd's 9·10⁹ and a named axiom excluding leases over about 131 years). Pinned in
`lease-fix10-11-12` (`e1c6e849a`, the merge of `b4fcf0f` into `lease-fix10-11`), 2026-12-08.

## The defect

`refresh` sets `expiry = time.Now().Add(extend + TTL)` (`lease.go:85` at upstream `f061acd09`). Go's
`Time.Add` keeps the monotonic reading only while the result's wall seconds since 1885 fit 33 bits
(go1.27.3 `time.go:192-203`, `addSec`, else `stripMono`), i.e. before 2157-03-16T12:56:32Z (Unix
5907646592, Perennial's `time.wallMonoWindow`). `Grant` accepts `TTL ≤ MaxLeaseTTL` = 9·10⁹ s (285 years,
`lessor.go:40, :286`), so `TTL > 5907646592 − now` (≈ 4.11·10⁹ s, 130.3 years on 2026-12-08) gives an
expiry without one. Then `Remaining` = `time.Until(expiry)` (`lease.go:117-124`), `expired` (`:51-53`)
and `expireExists`' `now.Before(item.time)` (`lessor.go:713-714`) compare wall clocks: a forward wall
step of Δ revokes the lease Δ before its TTL. The lessor has no injectable clock (`lessor.go:144`,
"use clockwork for testability" left to do), so the step is a hand-made reading (same monotonic value,
wall + Δ, set through `unsafe`) fed to the lessor's own computation `expiry.Sub(now)`.

A second strip, the monotonic sum's overflow (`time.go:1182-1186`), needs `mono + TTL·10⁹ ≥ 2^63`: with
upstream's 9·10⁹ s, about 7 years of process uptime.

## Tests

`server/lease/lease_ttl_window_test.go`:
- `TestLeaseExpiryKeepsMonotonicReading`: grants TTLs 3600 s, 946080000 s (fork only) and
  `5907646592 − now + 1 day`; each must be refused with `ErrLeaseTTLTooLarge` (only the last) or have
  an expiry with a monotonic reading (`m=` in `String()`).
- `TestLeaseRemainingIgnoresWallStep`: for the same leases, `expiry.Sub(now)` equals
  `expiry.Sub(stepped)` for a 30-day forward wall step.

Results:
- upstream `f061acd09` (go1.27.3): both fail, 3/3 (`/home/ubuntu/.claude-F/jobs/1c86e1ff/tmp/upstream-ttl/results.txt`):
  the 130.3-year lease's expiry is `2157-03-17 12:56:32.77 +0000 UTC` with no `m=`, and the step costs it
  exactly 720h; the 1-hour control loses 0s.
- fork `lease-fix12-test-before` (`f7d5bee`, on `84bbc6b`): both fail, 3/3 (the 30-year lease passes).
- fork `lease-fix12-test` (`7bc7e42`): both pass, 3/3; `go test ./server/lease/` passes; so does
  `./server/etcdserver/apply` (its `auth_test.go` grants `lease.MaxLeaseTTL`, still valid).
No existing test used a TTL above the cap (`lessor_test.go:542` grants `MaxLeaseTTL+1`, still refused).

## The cap and its derivation

`MaxLeaseTTL = 946080000` (30 × 365 days), `lease-fix12` (`b4fcf0f`), through the existing check in
`lessor.Grant` (`ttl > MaxLeaseTTL` → `ErrLeaseTTLTooLarge`; the only enforcement point; the server's
`LeaseGrant` reaches it through apply, the gRPC error is `ErrGRPCLeaseTTLTooLarge`). No new error.

- S3's wall bound: every reading is before 2125-01-01T00:00:00Z, `wallLimitSec` = 4891363200
  (`GooseLang/Ext/Clock/EnvAssumption.lean:69`).
- Go's window ends at 5907646592 (`time.wallMonoWindow`, `Perennial/Proof/time/Base.lean:117`).
- So every `now + d` with `d < 5907646592 − 4891363200 = 1016283392` s (32.2 years) keeps its reading.
- 30 years leaves 1016283392 − 946080000 = 70203392 s (2.2 years) for the extension added to the TTL
  (`Promote`'s `extend`, the election timeout, and its pile-up `delay`; Grant/Renew add 0).
- The monotonic sum fits too: S3's reading is below 2^62 ns, and 2^62 + 9.47·10¹⁷ ≈ 5.56·10¹⁸ < 2^63 − 1,
  which also closes stage B's monotonic-overflow strip (TTL > 146 years from a reading before 1979).
- What still strips: a `Promote` pile-up `delay` above 2.2 years (the saturated sum of fix10 included).
  These are N4's `addSec` class, "never `Expired`" under S3 (`notes/lease-stage-b.md` §1.2).
- So the cap keeps the monotonic reading only while `now + extend + delay + TTL` stays before 2157, that is
  while `extend + delay` is within about 2.2 years. etcd-dist's `LeasePromoteExtension` is 0, so its `extend` is
  the base window plus the election timeout; a pile-up `delay` above about 2.2 years is stage B's known
  no-monotonic class.

The client's `clientv3.MaxLeaseTTL` (`client/v3/options.go:69`, 9·10⁹) is not changed: it is
documentation only; the server refuses.

## Workload and other users of 9·10⁹ (etcd-grove)

Done on `lease-ttlcap/2026-12-08` (`6d88218f49`, `b4e89d2391`), merged into the pin bump:
- **The drivers' grants** (`examples/etcd/leasecatchup/leasecatchup.go`, `examples/etcd/authlease/authlease.go`,
  `examples/etcd/dist/client/authlease.go`, used by the dist client's lease-catchup too) and lease-timing's
  `clampTTL` constant (`examples/etcd/dist/leasetiming/leasetiming.go`) now use `lease.MaxLeaseTTL`; goose folds
  it, so at this pin their translations say `946080000`, and the Lean specs and definitions that named
  `9000000000` (`dist/client/{ownLease,noAuth,grantPut}`, `leasetiming/{clampTTL,Attempt,guaranteed}`,
  `RunDefs`, `RunLaw`, `AuthLeaseEnv`, `leasecatchup/Defs`) say `946080000` (ledger, 2026-12-08).
- **`deployment.MaxTTLBound` stays at 10⁹** (Upamanyu, #90 7523129542): `WellFormed` stays as permissive as
  possible; a configured `MaxTTL` in (946080000, 10⁹] is clamped by `clampTTL`; 10⁹ s (about 32 years) is still
  inside the monotonic window `MaxTTLBound` exists for. `typed.Workload.BoundsOk` is unchanged.
- The server's `lessor.Grant.spec` and the KV model's `maxLeaseTTL` say `946080000`.
- `examples/specreq/lease/lessor.go:54` uses `lease.MaxLeaseTTL+1`: unaffected.

## Upstream

`upstream: none` (etcd-io/etcd issues searched for "lease monotonic" and "MaxLeaseTTL": only #8493, closed, adopting go1.9 monotonic time; not reported, per the rules). Write-up:
`nonissues/etcd-lease-ttl-past-2157-wall-clock-expiry.md` (only TTLs above ≈130 years today; threshold
`5907646592 − now`), `blocks-proof: yes`. Draft: `/home/ubuntu/.claude-F/jobs/1c86e1ff/tmp/lease-ttl-window/`.
