---
upstream: none
checked: 2026-12-09
links: []
blocks-proof: yes
---

# lease: a lease that `Promote` spreads by more than a century loses its monotonic reading, and a renewal or a wall-clock step then expires it before the previous leader's renewal ran out

When a newly promoted lessor holds trillions of leases expiring together, `Promote`'s pile-up loop delays
the later ones by `1 s · expires / 750` plus the time the sort and the loop took. If the process has been
up long enough that its monotonic reading plus that delay, the extension and the TTL passes `2^63` ns
(292 years), `Time.Add` drops the new expiry's monotonic reading while its wall clock stays inside Go's
window (before 2157). The lease then expires by the wall clock. A forward wall-clock step makes the
revoke loop revoke it at once. A smaller step makes `Renew` replace it by `now + TTL`: `refreshKeepLater`
compares the two expiries with `After`, which compares wall clocks when one side has no monotonic
reading. Either way the lease can be revoked before a renewal that the previous leader acknowledged
just before the hand-over has run out.

**Why not an issue:** found by code reading. A test reaches it only through the representation of
`time.Time`, because it needs a process uptime of at least about 22 years together with at least about
2.76·10¹² leases in one `Promote`, or a 114-year pause inside the loop, and a wall-clock step of more
than a century. No etcd deployment comes near this.

## Proof

yes: the lease-timing proof's floor holds only in epochs whose `Promote` recorded a start. Under the
ruling r21 (3) (A), the start is recorded only if `xClass` holds and every piled refresh kept its
monotonic reading. The server cannot yet show that last condition, so it is one named hypothesis of the
floor's use (`notes/lease-stage-b.md` r21). `xClass` does not bound the pile-up delay, and S3 allows the
monotonic reading up to `2^62`. With both, the stripped record below is reachable and breaks `Renew`'s
growth (r20 (3), r21 (3)) and `Expired`'s floor.

## Notes

All references are to the fork `upamanyus/etcd`, branch `lease-fix10-11-12` (`e1c6e84`, the pin):
`server/lease/lessor.go` (`Promote` :535-594, `promoteDelay` :611, `Renew` :415-503,
`expireExists` :808-832) and `lease.go` (`refresh` :86-91, `refreshKeepLater` :100-107,
`addDurationSat` :112). Go's `time` is go1.27.3 (`Add`, `addSec`, `After`, `Now`).

### The mechanics

- **The refresh drops the monotonic reading in one of two ways.** `Lease.refresh(d)` is
  `time.Now().Add(addDurationSat(d, TTL·s))`. `Add` drops the monotonic reading in two cases.
  - **(a) The wall seconds leave the window.** The packed wall seconds since 1885, plus `d`'s seconds,
    exceed `2^33 − 1` (`addSec`). The wall clock moves to `ext` and lies after 2157-03-16.
  - **(b) The monotonic sum overflows.** `ext + d` passes `2^63 − 1`, and `Add`'s overflow check calls
    `stripMono`. If (a) did not also fire, the expiry's wall clock is before 2157.

  `ext` is the reading's monotonic value since the process started (`Now`: `mono − startNano`). For the
  model, S3's reading is `CLOCK_MONOTONIC`, with `ext < mono < 2^62`.
- **Case (a) is harmless under S3.** S3 puts every reading's wall clock before 2125, and fix12 caps the
  TTL at 30 years. So `Renew`'s new expiry has a wall clock before 2155, which is not `After` a record
  past 2157. The revoke loop's `now` is before 2125, and so is `Before` it too. This is the no-mono arm
  of r20 (3).
- **Case (b) is the problem.** The record's wall clock is inside the window, so it can be passed:
  - `After` (go1.27.3 `time.go:271`) compares `ext` only when both sides have a monotonic reading.
    Otherwise it compares `sec()`/`nsec()`, the wall clocks.
  - `Sub`, `Before` and `Until` do the same, and so do `Remaining`/`expired` and `expireExists`'
    `now.Before(item.time)`.
- **For (b), the sum `d` must exceed `2^63 − 1 − ext`.**
  - Because `ext < 2^62`, that means `d > 2^62` ns (146.1 years).
  - The record's wall clock must also stay before 2157. For the replacement by `Renew` it must be before
    2125 + TTL, because `Renew`'s reading is before 2125.
  - So the refresh's reading needs a wall clock before 2011 (before 1979 for the revoke route).
  - The wall clock is at least 1885 (`Now` packs no monotonic reading before it). So `d` is below 270
    years, and in Go `ext` is at least 22 years of process uptime.
- **The first loop never reaches (b).** It refreshes with `extend ≤ promoteDMax` and `TTL ≤ 30 y` from a
  reading before 2125 (`inclass_keeps_mono`). Only the piled refresh, `refresh(addDurationSat(delay,
  extend))`, has an unbounded `d`.
- **What `delay` is.** `delay = promoteDelay(expires, 750, remaining − baseWindow)`, which is
  `⌊10⁹·expires/750⌋ − gap`.
  - The count part is `10⁹·expires/750`.
  - The elapsed part is `−gap = baseWindow − remaining`. With equal expiries it is the monotonic time
    between the reading of the window's base and the reading of this lease (plus the sort's misorder,
    at most the sort's duration). It is at most the reading's `ext`.

### The schedule (count part; a violation)

The parameters:
- **The lessor.** Rate 1000, so the target is 750, and the extension is 1 s (etcd-dist's default,
  `leaseD`).
- **The leases.** Every lease has TTL 946080000 s (30 years, the cap). There are
  `n ≥ k = 2757969026892` (2.76·10¹²) of them, all in one window. The first loop's spread, at many more
  than 750 leases per second, stays inside the window, which widens with the delay.
- **The previous leader.** A client renewed lease `L` through the previous leader at real time `τ0`,
  just before that leader applied the new leader's claim (inside the lag the extension covers). The
  answer promises `L` until about `τ0 + TTL` (r5 §4, a promise handed over from claim `k < ε`).

The steps:
1. **The piled refresh.** `Promote` reaches `L`, the `k`-th lease of the window. It reads
   `ext = 4.6·10¹⁸` ns (145.8 years of uptime, below `2^62`) with the wall clock at 1975-01-01.
   - Its `delay` is `1021470h0m35.856s` (116.53 years), and `refresh` adds `d = delay + 1 s + 30 y =
     4.6234·10¹⁸`.
   - `ext + d = 9223372036856000000 > 2^63 − 1`, so the monotonic reading is dropped.
   - The wall seconds since 1885 are `7463426436 ≤ 2^33 − 1`. The expiry is 2121-07-05T06:00:36Z
     with no monotonic reading.
2. **The wall clock is stepped**, one second of real time later.
3. **The undercut.** Two routes, depending on the size of the step.
   - **The revoke route.** The step goes to 2122-01-01, which S3 allows (before 2125).
     - `expireExists`' `now.Before(item.time)` is false: the wall clocks are compared.
     - `findExpiredLeases`' `expired()` is true (`Until` is negative by the wall clocks), so `L` is
       revoked through raft at real time `τp + 1 s`, where `τp` is the end of `Promote`.
     - This is a violation if `Promote` took less than `τ0 + TTL − τp`, that is, less than about
       30 years.
   - **The `Renew` route.** The step goes to 2100-01-01, and `L` is renewed on the new leader at real
     time `r`.
     - `expired()` is false: by the wall clocks 21.5 years remain.
     - `n = Now().Add(30 y)` keeps its monotonic reading: its wall clock is 2129-12-25, and
       `ext + 30 y` does not overflow.
     - `n.After(expiry)` compares the wall clocks, 2129 against 2121, so it is true and
       `refreshKeepLater` replaces the expiry.
     - The new expiry is `r + 30 y` on the monotonic clock: 116.53 years earlier than the exact piled
       value `ext + d`.
     - It undercuts the handed-over promise `τ0 + TTL` if `r < τ0`, that is, if `Promote` ends and the
       `Renew` runs inside the lag between the claim and the previous leader's last acknowledged renewal
       (at most `D(1−ρ)/(1+ρ)` after the claim's confirmation, `ack_promise_le`).
     - In the model, steps take no real time, so this is reachable for any `D > 0`. In Go, `Promote`
       over 2.76·10¹² leases takes days, so it needs an extension of at least that (`xClass` allows up
       to 810 days; upstream's is the election timeout).
4. **The numbers' range.** The count is smallest with the reading near `2^62` and the TTL at its cap:
   - 2.697·10¹² leases, with `extend = promoteDMax`;
   - 2.749·10¹² with etcd-dist's 1 s;
   - 3.459·10¹² with a 1-second TTL (coordinator-E's "about 3.5·10¹²").

   With less uptime it grows, up to about 5.7·10¹² at 22 years.

`pile_nomono_test.go` here checks the mechanics only: steps 1 and 3, both routes, with `Promote` and
`Renew` not called. It uses the fork's `promoteDelay`/`addDurationSat`/`ttlDuration`, and the readings
are built in `time.Time`'s representation through `unsafe`. Copied into `server/lease` at `e1c6e84`,
go1.27.3, it fails deterministically:

```
$ go test ./lease -run TestPileRefreshKeepsMonotonicReading -v
    pile_nomono_test.go:75: delay 1021470h0m35.856s (116.53 years), the refresh adds 1284270h0m36.856s
    pile_nomono_test.go:76: piled expiry 2121-07-05 06:00:36.856 +0000 UTC
    pile_nomono_test.go:84: Renew's expiry 2129-12-25 00:00:00 +0000 UTC m=+5546080001.000000000, After the piled one: true; the piled one not yet expired: true
    pile_nomono_test.go:89: the piled expiry has no monotonic reading (wall clock in 2121): a Renew with the wall clock stepped to 2100 replaces it by one 116.53 years earlier on the monotonic clock
    pile_nomono_test.go:95: a reading one second after the refresh, with the wall clock stepped to 2122, finds the piled lease expired (expireExists' now.Before(item.time) is false)
--- FAIL: TestPileRefreshKeepsMonotonicReading (0.00s)
```

### The elapsed part alone: no client violation, but the proof's invariant breaks

Take any `expires > 750`, say the 752nd lease of a window of 1000 or more, so that its `delay` is about
1 s plus `E`. The piled reading has `ext = u0 + E`, where `u0` is the uptime at the window's base and `E`
is the time paused since then. The strip needs `2E + u0 + 1 s + D + TTL ≥ 2^63`.
- With `u0` = 1 day, a 30-year TTL and 1 s of extension: `E ≥ 4.1386·10¹⁸` ns (131.1 years), and then
  `ext = 4.1387·10¹⁸ < 2^62`.
- With the wall clock at the reading before 1964, the record is in case (b): S3 allows it, and so does
  any lease count of 1000 or more.

**The step that fails for the client.** `Renew` and the revoke loop wait for `le.mu`, which `Promote`
holds for at least `E/(1+ρ) ≥ 103` real years, because the strip needs `E > 2^62 − D − TTL` (113.9
years). Every handed-over promise is at most `τs + (D + TTL)/(1+ρ)`, about 29.3 years, so all have run
out first. A client-visible violation therefore needs the count part. Even with the most elapsed time a
violation allows (`E ≤ (1+ρ)(D + TTL)`), the count must be at least about 1.9·10¹².

**The step that fails for the proof.** The stripped record is still in a started epoch. A later
`Renew`'s entry is below it, so growth fails, and `Expired` can be true by the wall clock. So (A)'s
hypothesis fails here too.

### What bounds the lease count (none of it, today)

| Bound | What it gives | Reaches 2.7·10¹²? |
|---|---|---|
| `lessorMu`'s `⧖ (GMap.size M)` (`InvLessor.lean`) with `preceipt_lt` | `\|M\| < receiptBound`. `Promote.spec` takes `receiptBound ≤ 2^62`; the server has `≤ 2^48` (`etcdSteps`) | no: 2.8·10¹⁴ |
| §6 point 7's budget, 64 receipts per grant (`kvGrantIds_count`) | `\|U\| < 2^42` | dropped (r2), never built; 4.4·10¹² would not suffice anyway |
| The driver (`examples/etcd/dist/deployment` `boundsOk`, LeaseTiming) | `Ops · (Clients + Writers) ≤ 2^60 − 1` operations, each at most one grant | no: 1.15·10¹⁸ |
| `Robust`'s step bound `etcdSteps = 2^48` | nothing proved per lease | not today (below) |

The step bound can reach it without being lowered. A per-lease cost of at least 105 counted steps gives
`n < 2^48/105 < 2.697·10¹²`. Promote's first loop runs, per lease, `refresh` (`time.Now`, `Time.Add`
with `addSec`, `addDurationSat`, `ttlDuration`, the `expiryMu` lock), a `LeaseWithTime` allocation,
`RegisterOrUpdate` (a heap fix) and `scheduleCheckpointIfNeeded`, which is very likely more than 128
counted instructions (to be counted, as §6 point 7 counted 65 for a grant's proposal). Two ways to use it:
- **Inside `Promote`.** Raise the persistent receipt by 128 per first-loop iteration, giving
  `⧖ (128·n)` at the sort and so `n < 2^41` (2.2·10¹²) with `receiptBound ≤ 2^48`.
  `Promote.spec`'s premise goes from `2^62` to `2^48`, which its caller has.
- **In the lessor.** Keep `⧖ (128·|M|)` in `lessorMu`, raised by `Grant` and `Recover`.

A count bound alone does not close it: with S3's `2^62`, the elapsed part strips with 752 leases.

### The S3 change for the elapsed part

**The change.** `Clock.ReadingCond` (`GooseLang/Ext/Clock/EnvAssumption.lean:80`) would have
`sint.Z mono < 2 ^ 61` instead of `2 ^ 62`, meaning less than 73.1 years of machine uptime.

**Why it is enough with a count bound.** Then `ext < 2^61` and `−gap ≤ ext`. With `n < 2^41`:
`ext + delay + D + TTL < 2^61 + 2^61 + 10⁹·2^41/750 + 1 + promoteDMax + 30 y = 8.56·10¹⁸ < 2^63`, a
margin of 21 years. So no piled refresh reaches case (b). The count threshold under `2^61` is
2.697·10¹², and 2^42 would not be enough.

**What else it touches:**
- **The trusted definition.** `ReadingCond`, `readingCond_eq` and the doc text ("146 years" → "73
  years"). Every top-level statement over `Clock.EnvAssumption` covers fewer executions.
- **The sanity facts** (`EnvFacts.lean`): the reading-exists lemmas (`hp`, `hs : … < 2^62`) get
  restated at `2^61`. A perfect clock still satisfies them.
- **The specs that pass the bound on.** `ReadingDrift.lean`'s `readingCond_mono`/`read_mono_pos`,
  `Spec/time/{now_Atomic,runtimeNowAtomic,NowAtomic}.lean`, `LeaseRealTime.lean`'s reading bound,
  `leaseAnchor_mono_lt` and `Remaining.spec` (`remainingAt`, "in `(0, 2^62)`") must pass `2^61` for
  the new lemma. These are spec changes and move fingerprints.
- **What keeps working unchanged**, since `2^61 < 2^62` implies their hypotheses: everything else that
  uses `< 2^62`, namely `inclass_keeps_mono`, `PromoteFloor`'s ranges (`inclass_rem_bounds`,
  `pileInv_pile`), `SortByExpiry`, the tie's no-mono marker `2^62 ≤ x.m` (`LessorTimeTie.lean`) and the
  seal's `x.m < 2^62` (`InvLessor.lean`), and the lease cache's deadline (`ttl · 777777000`).
- **`xS3`** is unchanged as a definition (`ClockStepSat ReadingCond`), so its eight files get the
  tighter bound through it.

**(A)'s condition is too strong to discharge.** Even under `2^61` and `n < 2^41`, case (a) stays
reachable: a reading in 2100 plus a 93-year delay passes 2157. So "every piled refresh kept its
monotonic reading" cannot be proved. The dischargeable form is "no piled refresh overflowed its
monotonic sum" (`ext + d < 2^63`), with case (a)'s records taken by the tie's no-mono arm (r20 (3),
which also needs `refresh.spec` to state the stripped expiry's seconds).

### Same upstream

At etcd-io/etcd `main`, `refresh` is `Now().Add(extend + TTL·s)` without saturation, and `Renew` uses
`refresh(0)`, which replaces the expiry unconditionally. Upstream is therefore reached more easily: with
TTLs up to 285 years, case (a) already applies (`etcd-lease-ttl-past-2157-wall-clock-expiry`), and
case (b) needs only about 7 years of uptime. The fork's `refreshKeepLater` is what makes the `After`
comparison matter.
