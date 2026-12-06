# The lease-timing workload (etcd-grove#90)

A client-side TTL guarantee checked by a panicking workload in etcd_safe: a lease-based cache (clientv3
`leasing`'s pattern) whose holder of a lease of TTL `t`, its monotonic clock read at `t0` before sending,
serves reads from its own memory until `t0 + t·(1 − margin)`, checked for linearizability with everyone's
writes (since 2026-12-06; ledger below). The workload is `examples/etcd/dist/leasetiming` (its package doc
is the spec); its non-vacuity test is `go test ./etcd/dist/leasetiming` (examples module), its fault test
`LT_FAULT=1 go test -run TestFaultStaleLeader ./etcd/dist/leasetiming`.

Decisions (Upamanyu, relayed by coordinator-E on #90, 2026-12-06): (1) = (B), the only timing assumption
is a delta-only clock-drift condition, and etcd's stale-leader windows are fixed in the fork after a
failing Go test and an `issues/` entry each; Perennial gets only a nondeterministic per-machine clock
(S2); the drift condition lives in etcd-grove beside the other environment assumptions (S3).

## Stages

| stage | what | owner | state |
|---|---|---|---|
| S1 | the Go workload, its non-vacuity test; the deployment's `WellFormed`/`Compatible` | lease-timing | workload done; wiring lands with S3 |
| S2 | the per-machine clock in Perennial (`lease-clock/2026-12-06`) | coordinator-E's helper | design |
| S3 | the drift condition; the statements take the workload and the assumption | lease-timing | next |
| S4 | etcd's stale-leader windows: reproduce, `issues/`, fork fix (`lease-s4/2026-12-06`) | coordinator-E's helper | reproducing |
| S5 | the proof: timed lessor invariant, `Lease.expired` over the clock | lease-timing | after S2 |

S3's texts go to coordinator-E (for Upamanyu) and etcd-grove-03 (for Frans) before anything lands.

**Landing order** (coordinator-E, #90 7460483381; 7460497218). The wiring (the `leaseTiming` constructor
and its Go cases, OK'd as texts) widens `etcd_robust`/`etcd_robust_nocrash`, so it lands together with S5,
not earlier. S4 shows the workload's checks fail on the pinned code (three stale-leader windows), so the
statement is not true of it until the fork fixes land: an interim axiom on `leasetiming`'s functions
would be false. The order is therefore the S4 fork fixes, then S5 with the wiring. The statements'
docstring says what the checks' guarantee rests on: the clock-drift part of `etcdEnvAssumption` and the
fork's fixes of the three windows.

## Ledger: changes to the workload's checks

Newest first, as `notes/specs-only/ledger.md`: what changed from #90's issue body, and why.

### 2026-12-06: the scw becomes a lease-based cache (#90 7462849618, 7462876900, 7463079220)

- **Before.** The per-lease probe: grant/attach/txnPut/keepalive/check/revoke/idle steps on a client's own
  leases, with the timing checks (keys present and `TimeToLive`'s TTL ≥ `ttlFloor` before the deadline) and
  the expiry checks (a lease seen gone stays gone).
- **Why.** Upamanyu's target (7462849618): validate what a linearizable lease-based cache relies on
  (`client/v3/leasing`), not the server's lease API value by value. The TTL-value and per-key checks asserted
  more than such a cache needs, and needed two-clock corrections (`ttlFloor`, the entry below).
- **After** (design 7462876900, approved 7463079220, both assertions). kvremote's topology: an orchestrator
  (`remote.Run`'s pieces; `lintest.CounterClock` is the history's only time base), cache machines and writer
  machines. A cache owns key `k` through `k/own` attached to its lease (acquired by
  `Txn(If CreateRevision(k/own) = 0 Then Put(k/own, lease), Get(k) Else Get(k))`), serves cached reads while
  `now < t0 + TTL·(1 − m)`, writes with `If LeaseValue(k/own) = L`, renews by `KeepAliveOnce`, releases by
  dropping ownership then `Revoke`. Writers write with `leasing`'s guard `If CreateRevision(k/own) = 0`.
  Assertion 1: porcupine over a register per key (`Model`; new: lintest's register models have no unknown
  outcomes and txnwork's models revisions, which the ownership keys move). Assertion 2: the cache told its
  lease (`KeepAliveOnce` TTL ≤ 0) or `k/own` (the owner's guard failed and its Else `Get(k/own)` finds it
  absent or with another lease) is gone while `now < deadline` panics. Gone: the probe, the TTL-value and
  per-key checks, the expiry checks, `ttlFloor` (supersedes the two-clock entry below and the TTL-check
  entries further down). Kept: `rhoPpm`, `marginPpm`, uniform choices, TTL uniform in `[1, maxTTL]`.
- **Departures from the design text.** An `Idle` operation (a wait uniform in `[0, maxTTL]` s) on every
  machine: with millisecond operations a uniform generator renews every key long before any TTL, so no lease
  would expire on its own; the wait is a choice of the program, uniform, not a weighting. A lease granted
  for an acquisition that takes the Else branch is left to expire. The deployment's `Workload` gains
  `Writers` (the Go side only, like `MaxTTL`: Lean's `Workload` has no `leaseTiming` yet).
- **Non-vacuity** (3 members, 2 caches, 2 writers, 100 operations each, maxTTL 2; three rounds, ~35 s each,
  porcupine Ok in each): cached reads 9/14/10, writers' writes refused 13/12/23, applied after expiry 8/5/5,
  after release 7/3/6, renewals 9/6/11 (of 400 operations).
- **Fault test, unfixed pin** (`a86c6b48653c`): `TestFaultStaleLeader` (members as processes; leadership moved
  to member 0, which is SIGSTOPped 3 s per cycle, TTL 2 s; machines talk to members 1 and 2 only) **found
  nothing**: 14 cycles (16 caches, 4 writers, 400 operations each), 5 cycles (40 caches, 120 operations), and
  a 53-cycle run (40 caches, 300 operations) killed by SIGKILL before porcupine finished (cause not
  identified; no OOM line visible). Why the workload rarely meets the window: at most `NKeys` = 3 leases are
  owned at once; an owned lease is a victim only if its owner's renewal is sent in the ~1.5 s before the
  resume, after the followers learned the new leader, with no Get of the key past the deadline before it;
  and the stale leader's first `maxPendingRevokes` (16) revocations are lost, only later ones forwarded
  (`issues/etcd-lease-revoke-stale-leader.md`). Not confirmed either way: whether the stale revocation fired
  in these runs (the members log nothing). Open: member logs (or a revoke counter) to confirm the
  revocations, then decide with coordinator-E between longer runs and deployment sizes that make the
  window likely (S4's own reproduction renews 40 leases every second).

### 2026-12-06: the live check's TTL bound accounts for the drift between two clocks

- **Now.** While live (`t2 < deadline`), `TimeToLive`'s `TTL ≥ ⌊deadline − t2⌋`. Here `deadline − t2` is on
  the client's clock, while `TTL` is the answering primary's `Remaining()`, on its own clock.
- **Defect.** It is not provable under the drift assumption with the current margin. Let E be the lease's
  real-time expiry bound on the primary (§10 of `lease-timing-s5.md`), τ₂ the real time of `t2`, and τ_n ≤ τ₂ that
  of the primary's `Remaining` read. The primary's remaining time is at least `(1−ρ)(E − τ₂)` on its clock. The
  client's `deadline − t2` is at most `(1+ρ)(τ_dl − τ₂)`, with `τ_dl ≤ τ0 + TTL(1−m)/(1−ρ)` and `E ≥ τ0 + TTL/(1+ρ)`.
  So the check holds in the worst case for every `τ₂` only if `(1−ρ)/(1+ρ) ≥ (1+ρ)(1−m)/(1−ρ)`, i.e.
  `m ≥ 4ρ/(1+ρ)²`. That is 33.1% at ρ = 10%, against the workload's 22.2%. (At 500 ppm, 1999 ppm against
  1001: it was never provable. My 2026-12-06 entry below assumed the two clocks agree.)
- **Evidence.** The arithmetic above; worst case: the client's clock fast by ρ, the primary's slow by ρ.
- **Proposed** (two ways, for coordinator-E):
  - (a) The check accounts for the two clocks: `TTL ≥ ⌊(deadline − t2)·(1−ρ)/(1+ρ)⌋`, computed in integer
    ppm. Provable with the current margin: `m ≥ 2ρ/(1+ρ)` gives `τ_dl ≤ E`, hence
    `remaining ≥ (1−ρ)/(1+ρ)·(deadline − t2)`. Still stronger than the issue body's `TTL > 0`, which was false.
  - (b) Keep the check and raise the margin to `⌈4ρ/(1+ρ)²⌉` (330 579 ppm at ρ = 10%: a 10 s lease is relied
    on for about 6.7 s).
- **Decision.** (a), coordinator-E, #90 7462775359: asserting what correct etcd does not guarantee is the defect; (b) would shrink the core guarantee. Done: `ttlFloor` in `leasetiming.go`, its doc comment, `TestTTLFloor`; the non-vacuity test still reaches every check (about 2500 live checks per round).

### 2026-12-06: ρ = 10%, the margin ⌈2ρ/(1−ρ)⌉ = 222223 ppm

- **Before.** `rhoPpm = 500`, presented as "Linux's NTP slew bound", margin 1001 ppm.
- **Defect.** No such bound on the target configuration C: chronyd sets `CLOCK_MONOTONIC`'s rate through
  `ADJ_TICK | ADJ_FREQUENCY` (±10%) and slews at up to its default `maxslewrate` (83333 ppm), and C's
  chrony.conf sets none; the kernel bounds no rate below about 22% (`examples/clockdrift/doc.go`, with
  measurements, citations and what is assumed).
- **After.** `rhoPpm = 100000` (chronyd's range on C as configured; the other clauses assumed), margin
  222223 ppm: a client relies on a 10 s lease for about 7.78 s of its own clock. C is not changed.
- **ρ is one named constant.** `drift_chain` is margin-free (`GooseLang/Ext/Clock/DriftLemmas.lean`), so
  a tighter ρ later (a slew cap on C, or a measured bound) is a one-line change of the constant and of
  the workload's margin, with no re-proof.
- **Decision.** Upamanyu, relayed by coordinator-E, #90 7461295694 ("do whatever is more realistic").

### 2026-12-06: the step table gains `attach` and `txnPut`

- **Before.** grant, keepalive, check, revoke, idle; one key per lease.
- **Gap.** The API's users attach several keys to one lease after the Grant (k8s's
  `apiserver/pkg/storage/etcd3/lease_manager.go:91-115`, which keeps exactly this send-time deadline,
  with zero margin) and write lease-attached keys inside a Txn (`client/v3/concurrency/mutex.go:118`,
  `election.go:75,117`).
- **After.** `attach` (a Put of a new key with the lease) and `txnPut` (the same inside
  `If(CreateRevision = 0) Then(Put) Else(Get)`, Mutex's shape), drawn uniformly with the rest. The check
  reads the lease's key prefix: every acknowledged key present while live, every returned key one that was
  attempted, none once gone. A successful Txn on a new key must take its `Then` branch.
- **Decision.** coordinator-E, #90 7455701103. Streaming `KeepAlive` stays out, recorded as a coverage gap:
  its sends are clientv3's own, so there is no send time to anchor a deadline to.

### 2026-12-06: `margin` derived from a named ρ

- **Before.** `margin = 2ρ` = 1000 ppm, a bare number.
- **Defect.** Just under coordinator-E's `2ρ/(1 − ρ)` (≈ 1000.5 ppm). The bound the proof needs is
  `2ρ/(1 + ρ)` (the client's deadline is at most `t(1 − margin)/(1 − ρ)` of real time, the leader's
  expiry at least `t/(1 + ρ)`), which 1000 ppm meets; the requested form is the conservative one.
- **After.** `rhoPpm = 500` (then thought to be Linux's NTP slew bound; superseded above: ρ = 10%) and
  `marginPpm = ⌈2ρ/(1 − ρ)⌉ = 1001`, computed by a constant expression rounding up; `TestMargin` checks
  `marginPpm·(10⁶ − ρ) ≥ 2ρ·10⁶` and that it is the least such.
- **Decision.** coordinator-E, #90 7455701103.

### 2026-12-06: "found" is `GrantedTTL > 0`, not `TTL ≠ -1`

- **Before (issue body).** A check sees the lease gone when `TimeToLive` answers -1.
- **Defect.** A lease past its expiry and not yet revoked answers `TTL ≤ -1` while it and its keys still
  exist: `TTL` is `int64(le.Remaining().Seconds())` (`etcdserver/v3_server.go:651`), negative after expiry,
  and the revoke loop runs every 500 ms and retries an expired lease only after
  `expiredLeaseRetryInterval` (`lease/lessor.go:648-660`, `:721`). Marking it gone made the expiry checks
  (its key absent, a Put with it failing) false of Go.
- **Evidence.** Code reading of the pinned fork (`a86c6b48653c`); v3rpc's not-found answer is
  `{ID, TTL: -1}` with no `GrantedTTL` (`api/v3rpc/lease.go:67-72`), while a found lease carries its granted
  TTL, at least the server's minimum.
- **After.** Found is `GrantedTTL > 0`. Seen gone: not found, or a successful `Revoke` (which etcd applies
  through raft before answering, so later linearizable reads see it).
- **Decision.** coordinator-E, #90 7455701103.

### 2026-12-06: the live check is `TTL ≥ ⌊deadline − t2⌋`, not `TTL > 0`

- **Before (issue body).** Before the deadline, `TimeToLive`'s TTL is above 0.
- **Defect.** False of Go: the truncation above answers `TTL 0` for a live lease in its last second.
- **After.** Before the deadline, the lease is found and `TTL ≥ ⌊(deadline − t2)/1 s⌋`: the leader's
  remaining time at the read is at least `deadline − t2`, and truncation is monotone. Stronger than the
  original, and what a leasing cache would read.
- **Decision.** coordinator-E, #90 7455701103.

## Harness pitfall: `etcdstart` members serve only raft on the peer port

`examples/lib/etcdstart`'s `NewMember` serves `s.RaftHandler()` alone on a member's peer listener, not
etcd's lease handlers (`/leases`, `/leases/internal`). In a multi-member cluster started through it, a
follower's forwarded `TimeToLive` or `LeaseRenew` gets HTTP 404, which `leasehttp` reads as
`ErrLeaseNotFound` (`lease/leasehttp/http.go:204-205,262-263`): `TimeToLive` answers -1 for a live lease,
`KeepAlive` "not found". Measured: 200 of 200 `TimeToLive`s through a follower, 0 of 200 through the leader.
etcd_safe's member program (`examples/etcd/dist/server`, `etcdhttp.NewPeerHandler`) serves the full peer
handler; the lease-timing test runs on it.

Audit of the repository's multi-member lease traffic over raft-only peers (2026-12-06): none silently
mis-tests lease behaviour through followers.
- Affected but harmless, the 404 documented: `examples/etcd/leaseN` (TimeToLive of a never-granted id;
  `notes/leaseN-plan.md`), `examples/etcd/authlease` (only refusals, decided on the receiving member before
  forwarding), `examples/k8s/etcd3/streamerr_test.go` (never-granted ids, error types only).
- Relying on the 404 on purpose, as evidence: `leasecatchup`'s `TestLeasePeersOk` (the premise
  `leasePeersOk`), `dist/putgetk`'s `TestLeasePeers` (`notes/p2-serve.md` §8), and
  `notes/auth-lease-scope/zz_authlease3_examples_test.go` (E10). These change meaning once the peer
  handler is served (#89 retires `leasePeersOk`).
- Serving the lease handler themselves: `examples/etcd/lease/leasekv_cluster_test.go`,
  `ctxsweep_test.go`, `examples/etcd/leasegrant/leasegrant_cluster_test.go`; `leasesnap` uses etcd's
  integration framework.
- Single-member, where a not-yet-leader member's own forwarded `TimeToLive` 404s too:
  `examples/specreq/clientv3lease/member.go:73-80` records it.

A new multi-member test of lease reads or renewals through followers should run `server.MainLogger`, or
mount `s.LeaseHandler()` beside `s.RaftHandler()` as `examples/etcd/lease/leasekv_cluster_test.go` does.
