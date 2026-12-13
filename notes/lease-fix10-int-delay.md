# lease-fix10: upstream's float `delay` replaced by its exact integer truncation, plus saturation; within ±1 ns on etcd's range (etcd-grove#90)

This is not a bug fix in etcd. It works around a Perennial gap, and adds a guard against wrapping that
upstream lacks (see "Upstream" below). Perennial's Goose model leaves float64 arithmetic uninterpreted,
so the proof of `lessor.Promote` could not use the pile-up `delay`, which upstream computes in float64.
The fork computes `delay` exactly in int64. It also saturates the int64 sums that set a refreshed
expiry; upstream wraps them. Upstream keeps its float form, and neither change is proposed upstream.
Upamanyu chose this option ("Do the integer thing", B1 (c), #90 7512315263).

## The branches

All are on fork `upamanyus/etcd`, base `84bbc6b` (`lease-fix9`), which contains `94728676f`.

| branch | head | contents |
|---|---|---|
| `lease-fix10` | `f3380c9` | the fix only: `server/lease/{lessor,lease}.go` |
| `lease-fix10-test-before` | `e9306f5` | the wrap tests on `25bfbf4`, without saturation (they fail) |
| `lease-fix10-test` | `8f31029` | the fix plus every test (they pass) |
| `lease-fix10-11` | `90e3e07` | `lease-fix10` merged with `lease-fix11` @ `73400ee`: the pin combining both |

`lease-fix10`'s commits:
- `f2c6bf9`: the integer `promoteDelay`.
- `25bfbf4`: its overflow range, in the doc comment.
- `1b8f9d0`: the refresh sums saturate.
- `f3380c9`: `promoteDelay` saturates upward, and `math.MaxInt64` absorbs in `addDurationSat`.

## Old code (84bbc6b)

```go
// lessor.go:560-567, in Promote's pile-up loop
		rateDelay := float64(time.Second) * (float64(expires) / float64(targetExpiresPerSecond))
		rateDelay -= float64(remaining - baseWindow)
		delay := time.Duration(rateDelay)
		nextWindow = baseWindow + delay
		l.refresh(delay + extend)

// lease.go:84-85
func (l *Lease) refresh(extend time.Duration) {
	newExpiry := time.Now().Add(extend + time.Duration(l.getRemainingTTL())*time.Second)
// lease.go:99, refreshKeepLater
	newExpiry := time.Now().Add(time.Duration(l.getRemainingTTL()) * time.Second)
```

## New code (f3380c9)

```go
// lessor.go:564-566
		delay := promoteDelay(expires, targetExpiresPerSecond, remaining-baseWindow)
		nextWindow = baseWindow + delay
		l.refresh(addDurationSat(delay, extend))

// lessor.go:588
func promoteDelay(expires, target int, gap time.Duration) time.Duration {
	sec := int64(time.Second)
	e := int64(expires)
	t := int64(target)
	g := int64(gap)
	if t < 1 {
		t = 1
	}
	if e/t > math.MaxInt64/sec {
		return math.MaxInt64
	}
	// sec*e = sec*(e/t)*t + sec*(e%t), and 0 <= sec*(e%t) < sec*t.
	hi := sec * (e / t)     // at most math.MaxInt64
	lo := sec * (e % t) / t // in [0, sec)
	r := sec * (e % t) % t  // sec*e - t*(hi+lo)
	// d = hi - g + lo, saturated: hi, lo >= 0, so only an upward overflow
	if g < 0 && hi > math.MaxInt64+g {
		return math.MaxInt64
	}
	d := hi - g
	if d > math.MaxInt64-lo {
		return math.MaxInt64
	}
	d += lo
	if d < 0 && r != 0 {
		d++ // the exact value d + r/t is negative and not an integer: truncate toward zero
	}
	return time.Duration(d)
}

// lease.go:86-87, 101
	newExpiry := time.Now().Add(addDurationSat(extend, ttlDuration(l.getRemainingTTL())))
	newExpiry := time.Now().Add(ttlDuration(l.getRemainingTTL()))   // refreshKeepLater

// lease.go:112
func addDurationSat(a, b time.Duration) time.Duration {
	if a == math.MaxInt64 || b == math.MaxInt64 {
		return math.MaxInt64
	}
	if b > 0 && a > math.MaxInt64-b {
		return math.MaxInt64
	}
	if b < 0 && a < math.MinInt64-b {
		return math.MinInt64
	}
	return a + b
}

// lease.go:128
func ttlDuration(ttl int64) time.Duration {
	if ttl > math.MaxInt64/int64(time.Second) {
		return math.MaxInt64
	}
	if ttl < math.MinInt64/int64(time.Second) {
		return math.MinInt64
	}
	return time.Duration(ttl) * time.Second
}
```

The code uses only int64 `+ - * / %` and comparisons: no floats, and no `math/big`.

## The exact semantics

Write `K = math.MaxInt64 / time.Second = 9223372036`, `X = 10⁹·e/t` and `x = X − g`. Take `e ≥ 0` and
`1 ≤ t ≤ 9223372036`; a `t` below 1 is taken as 1.

1. **`promoteDelay(e, t, g)`:**
   - When `e/t ≤ K`, it returns `min(trunc(x), MaxInt64)`. Here `trunc` truncates toward zero, as Go's
     float-to-int conversion does.
   - When `e/t > K`, it returns `MaxInt64`. In that case `X > MaxInt64`, so the result is
     `min(trunc(x), MaxInt64)` unless a positive `g` brings `x` back into range. Then the result is later
     than the exact value. That needs more than 6.9·10¹² leases at the default rate.
   - It never saturates downward: `g ≤ MaxInt64` and `X ≥ 0`, so `x ≥ −MaxInt64`.
   - No intermediate overflows:
     - `hi ≤ K·10⁹ < MaxInt64`, and `lo < 10⁹`.
     - `sec·(e%t) < 10⁹·t`, which fits for `t ≤ 9223372036`.
     - Each addition is checked before it is made.
   - So the delay is **never earlier than the exact one** wherever the exact one is an int64.
2. **`addDurationSat(a, b)`:**
   - If either argument is `MaxInt64`, the result is `MaxInt64`: a saturated value stays saturated.
   - Otherwise the result is `a + b`, clamped to `[MinInt64, MaxInt64]`.
3. **`ttlDuration(r)`:** `r·time.Second`, clamped to the int64 bounds.
   - A TTL is at most `MaxLeaseTTL` (9·10⁹ s, which is below `K`), so this never clamps for a granted TTL.
   - A checkpointed `remainingTTL` is not range-checked.
4. **The refreshed expiry:**
   - `refresh(extend)` sets the expiry to `Now().Add(Dur)` with `Dur = addDurationSat(extend, ttlDuration(r))`.
   - `Promote`'s pile-up loop passes `extend' = addDurationSat(delay, extend)`.
   - For every input, `Dur ≥ min(exact sum, MaxInt64)`, the exact sum being `delay + extend + r·10⁹`.
     The reasons:
     - an upward overflow absorbs into `MaxInt64`;
     - a downward clamp to `MinInt64` is later than the exact sum.
   - `Dur` equals the exact sum when no partial sum overflows and no operand equals `MaxInt64`.
   - Saturated, the expiry is `now + 292.27 years`.
   - Strictly "later than exact" is impossible when the exact sum exceeds `MaxInt64`, because `Time.Add`
     takes a single Duration. The saturated expiry is then 292 years out: earlier than the exact
     value, but far beyond any horizon that matters.
5. **`time.Time.Add` does not wrap** (go1.27.3 `time/time.go`):
   - It splits `d` into seconds and nanoseconds and carries into the wall clock (`addSec`).
   - A wall clock with a monotonic reading keeps its seconds in a 33-bit packed field. Past 2157, `addSec`
     drops the monotonic reading (`stripMono`) and keeps the seconds in `ext`, saturating them at
     `±(2^63−1)`.
   - If the monotonic reading `ext + d` would overflow, `Add` also drops it.
   - So `Now().Add(MaxInt64)` is exactly now + 292 years on the wall clock, with no monotonic reading.
     That lease's `Remaining()`/`expired()` then compare wall clocks: `Sub` without monotonic readings,
     which saturates to ±`maxDuration`.
6. **Equivalence with the float form:**
   - **The bound:** `|int − float| ≤ 1 ns` wherever `X ≤ 2^50` ns and `|g| ≤ 2^50` ns (13 days). Each of
     the three float roundings has a relative error of at most 2^-53; together they come to about
     0.5 ns.
   - **Both directions occur.** At etcd's `t = 750` with up to 10⁷ leases, only
     `float ≤ int ≤ float + 1` was seen. That happens at exact integer values, where the float lands just
     below and truncates one lower.
   - **Larger magnitudes** also give `int = float − 1`, at `t = 7` and in the random cases.
   - **Between 2^50 and 2^63 ns,** the float drifts by up to 1978 ns. The integer form stays exact.
   - **Past 2^63 ns** (`e/t > K`, more than 6.9·10¹² leases at t = 750), the float conversion is
     implementation-dependent (amd64: `MinInt64`). The integer form returns `MaxInt64`.
7. **A `t` below 1** comes from a revoke rate of 1 or less, where the float form divides by zero. The
   fork takes `t` as 1. No etcd configuration reaches this: the rate is always 1000, or 10 in the
   package's tests.

## Ranges in etcd

- **`target`:** `(3·leaseRevokeRate)/4`, which is 750 in etcd. `leaseRevokeRate` is unexported, always
  the default 1000; the package's tests use 10, so `t = 7`.
- **`expires`:** in `(target, len(leaseMap)]`.
- **`gap`:** `remaining − baseWindow`.
  - At most the previous window: 1 s, or the previous delay.
  - Below zero only by the loop's elapsed time.
- **`extend`:** the fork's `LeasePromoteExtensionOrDefault()`, 1 s by default. It is configurable and has
  no upper bound.

## The tests (`lease-fix10-test` @ `8f31029`, go1.27.3, one run at a time)

### Equivalence, re-run on the final form

All pass in 10 s.

| test | cases | equal | int = float+1 | int = float−1 | max \|diff\| |
|---|---|---|---|---|---|
| exhaustive: t ∈ 1..1500, e ∈ (t, 4t+64], g ∈ {0, ±1, ±2, ±3 ns, ±1 s} | 31,259,250 | 31,251,690 | 7,560 | 0 | 1 ns |
| etcd: t = 750, every e ≤ 10⁷, g ∈ {0, previous delay, random in [−1 ms, previous delay]} | 29,997,750 | 29,787,537 | 210,213 | 0 | 1 ns |
| the package's tests: t = 7, the same | 29,999,979 | 28,859,991 | 0 | 1,139,988 | 1 ns |
| random: t ≤ 2^20, e/t ≤ 2^20, \|g\| ≤ 2^50 | 20,000,000 | 19,784,810 | 96,012 | 119,178 | 1 ns |
| edges within 2^50 ns | 378 | 374 | 4 | 0 | 1 ns |

These counts are identical before and after saturation: on etcd's range nothing changed.

- **Checked against the exact value:** `math/big` rationals, in 10⁶ random cases and every edge case,
  with no mismatch.
- **Large counts** (`TestPromoteDelayLargeCounts`):
  - Inputs: e ∈ {9.2·10⁹, 9,223,372,036, 9,223,372,037, 9.3·10⁹, 10¹², 6,917,529,027,641, MaxInt64}, both
    sides of `e/t = K`, and 200,000 random e per target. Targets: 1, 2, 7, 750, 1000, 2^20, 2^33 and
    9223372036. Gaps: 0, ±1, ±1 s and ±2^50.
  - **6,999,782 cases are exact.** In these the exact value fits and `e/t ≤ K`, and the float differs by
    at most 1978 ns.
  - **2,158,843 cases saturate to `MaxInt64`,** as expected.

### No wrap: fails 3/3 before, passes 3/3 after

The tests:
- **`TestPromoteRefreshNoWrap`:** `Promote(8 years)` on a lease of `MaxLeaseTTL`.
- **`TestPromotePileupNoWrap`:** a revoke rate of 4, six leases of `MaxLeaseTTL`, and an extension 1 s
  below the limit. The first refresh fits, and the pile-up refresh's delay of 4/3 to 2 s pushes it over.
- **`TestPromoteDelayNoWrap`:** 11 crafted (e, t, gap) cases (6.9·10¹² and 7·10¹² leases, MaxInt64,
  `e/t = K` on both sides, gaps of ±2^62, `MinInt64+1` and `MaxInt64`) against the exact value. The test
  expects `MaxInt64` where the exact value does not fit, and nothing below the exact value where it does.
- **`TestPromoteSaturatedDelayRefresh`** (after the fix only, since it calls `addDurationSat`): a
  saturated delay through `refresh(addDurationSat(delay, extend))` stays at now + `MaxInt64`, for any
  extension in {0, 1 s, −1 h, ±MaxInt64} and TTL in {1, `MaxLeaseTTL`}.

The results:
- **Before** (`lease-fix10-test-before` @ `e9306f5`): all three tests fail on each of 3 runs.
  - `Remaining()` is −2,554,015 h for the refresh test and −2,562,047 h for the pile-up test: the lease is
    expired at once.
  - 8 of the 11 `promoteDelay` cases wrap. For example, `promoteDelay(6917529028000, 750, 0)` gives
    −9223372036376218282.
- **After** (`lease-fix10-test` @ `8f31029`): all four pass on each of 3 runs.
- `go test ./server/lease/` passes on `lease-fix10`, on `lease-fix10-test` and on `lease-fix10-11`, and
  `go build ./server/...` builds.

### `lease-fix10-11` (`90e3e07`)

Both fixes' tests were run on it: fix10's tests, and fix11's `TestLessorExpireAndPromoteAgain` and
`TestLeasePrimaryTwoClaimsReleaseRenew`, copied in from `lease-fix11-test` (`8ae7de7`). All pass.
The merge is clean: fix11 adds 9 lines at the top of `Promote`.

## Upstream (etcd-io/etcd@f061acd09)

- **The same wrap:** `TestPromoteRefreshNoWrap` and `TestPromotePileupNoWrap`, copied unchanged into
  `server/lease`, fail on 3/3 runs with the same output (`tmp/upstream-promote/etcd-wrap`). Upstream's
  refresh is the same `extend + Duration(ttl)*time.Second` (`lease.go:85`), and its pile-up loop passes
  `delay + extend`.
- **The float delay:** past 6.9·10¹² leases it converts out of range (amd64: `MinInt64`).
- **Reachability:**
  - Upstream's extension is `ElectionTimeout()`, which is at most 50 s (`maxElectionMs`).
  - So only the pile-up delay can wrap the sum: about 1.7·10¹¹ leases in one window, each with a TTL
    above 278 years.
  - The fork's configurable `LeasePromoteExtension` adds another route: any extension above 7.1 years.
- **Recorded as a non-issue** (`nonissues/etcd-lease-refresh-wrap.md`), `blocks-proof: no`
  because the fork fixes it. Not reported upstream.

## What the proof gets

- **`delay` is an integer:** `delay = min(trunc(10⁹·e/t − gap), MaxInt64)` on `e/t ≤ K`, and
  `MaxInt64` beyond.
- **The refreshed duration** is `≥ min(delay + extend + TTL·10⁹, MaxInt64)`, with no wrap. With the floor
  from the sorted order (`sort.«Sort».wp_gapLess`), the pile-up refresh gives
  `expiry ≥ s + min(D + TTL, 2^63−1 ns)` whenever `delay ≥ 0`.
- **No lease-count bound is needed.** Every overflow saturates upward, so the premise bounding the number
  of leases (N3's `receiptBound` premise on `Promote.spec`) is not needed for the absence of a wrap.
- **What the floor still needs:**
  - To state the floor as `s + D + TTL` itself, rather than its `min` with 292 years, the proof needs
    `D + MaxLeaseTTL·10⁹ ≤ 2^63−1`, that is, `D ≤ 7.1` years. That is a configuration premise, not a
    lease-count one.
  - The floor also needs `delay ≥ 0` when it is not saturated. `gap` can be negative by the loop's
    elapsed time. This note has not checked that point; it is for the proof.

## The per-writer table's `Grant`, `Renew`, `Promote` and `refresh` rows, re-run at the final pin `e1c6e849a`

The final pin is `lease-fix10-11-12` (`e1c6e849a`): this fix, fix11 and fix12 (`MaxLeaseTTL` = 946080000 s,
`notes/lease-fix12-ttl-cap.md`). The rows are those of `notes/lease-stage-b.md` §5. `ls` = `server/lease/lessor.go`
and `lg` = `server/lease/lease.go`, both at `e1c6e849a`. fix12 adds 14 lines at the top of `lessor.go`, so every
`ls` line is 14 below its number at `90e3e07`. Write `K = 9223372036`.

| Writer | Location | Verdict at `e1c6e849a` |
|---|---|---|
| `refresh(0)` in `Grant` (primary) | `ls:324-325` (cap check `ls:305`) | **Kept.** The duration is `addDurationSat(0, ttlDuration(ttl))`, and `ttl ≤ 946080000 < K`, so it is exactly `ttl·10⁹` (below `MaxInt64`), as before. The entry, its anchor, `t = ttl` and the payload `Wg` are unchanged. New with fix12: `now + ttl` is before 2157 for every reading before 2125 (S3), so the expiry keeps its monotonic reading (no `addSec` strip). |
| `refreshKeepLater` in `Renew` | `ls:497` (check `ls:468`; waits `ls:443`, `:489`) | **Kept.** The new value is `Now().Add(ttlDuration(ttl))`, exact for `ttl ≤ 946080000`. The epoch argument is fix11's: `Promote` always stores a fresh channel (`ls:548`) and closes the old one first (`ls:545-547`). The keep case, the anchor and L1 are unchanged. |
| `refresh(extend)`, `Promote`'s first loop | `ls:552` (close `ls:545-547`) | **Kept.** The duration is `addDurationSat(extend, ttl·10⁹)`. It is exact unless `extend > MaxInt64 − ttl·10⁹` (about 262 years); past that it saturates upward to `MaxInt64` instead of wrapping into the past. In etcd-dist, `LeasePromoteExtension` is 0, so `extend` is the base window plus the election timeout: exact, and `now + extend + ttl` stays before 2157. The epoch, `epochStart`/`promoRecK` and `Wp` are as at fix11. |
| `refresh(addDurationSat(delay, extend))`, pile-up | `ls:589` (delay `ls:587`, `promoteDelay` `ls:611`) | **Kept; the floor's premise changes form.** `delay` is `promoteDelay`'s exact truncation while `e/t ≤ K` (`t = 750`), and `MaxInt64` beyond (upward). Both sums saturate upward, so the refreshed duration is at least `min(delay + extend + ttl·10⁹, MaxInt64)`, with no wrap and no lease-count premise. §2.2's floor needs `delay ≥ 0` and `D + TTL ≤ MaxInt64` ns. The second follows from `ttl ≤ 946080000` plus a bound on `extend + delay` (coordinator-E's condition 1: from the cap and `LeasePromoteExtension = 0`). A `delay` above about 2.2 years strips the monotonic reading (fix12's window): that is stage B's known no-monotonic class (§1.2). No proof here uses the floor yet. |
| `Lease.refresh` / `refreshKeepLater` themselves | `lg:86-91`, `lg:100-107` | **Specs changed (ledger, 2026-12-08).** The posts state the saturating `W64 (addDurationSatZ (sint.Z d) (ttlDurationZ (sint.Z rem)))` (resp. `W64 (ttlDurationZ …)`). This equals the old wrapping sum whenever that sum stays in `[MinInt64, MaxInt64]` and no operand is `MaxInt64`. |

**Proved at this pin (2026-12-08):** `promoteDelay`, `addDurationSat` and `ttlDuration`, against their specs (see
`Proof/go_etcd_io/etcd/server/v3/lease/SatArith.lean`). `Promote`'s proof calls the first two in place of the
float steps, with no `sorry`. `promoteDelay.spec` gives the exact value under `0 ≤ e` and `1 ≤ t ≤ K`.
