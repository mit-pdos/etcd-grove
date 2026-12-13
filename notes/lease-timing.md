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
| S3 | the drift condition; the statements take the workload and the assumption | lease-timing | stated (`Clock.EnvAssumption`), packet `lease-timing-s3-packet.md` out for review; transfer waits on Perennial (`perennial-changes.md`) |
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

### 2026-12-07: the fix's `Renew` drops `Promote`'s extension (a gap in `lease-fix2`; fix `lease-fix3`, pending the pin move)

- **Gap.** In the fix (`lease-fix2/2026-12-06`, `102a12b5d8`), `lessor.Renew` sets the expiry to `now + TTL`
  (`refresh(0)`), even right after `Promote(D)` set `now + TTL + D`. `D` is what covers the renewals the previous
  primary A acknowledged: `waitLeaseAckWindow` accepts the current confirmation, which may have read before the
  renewal (`c < r ≤ c + δ`), so A's promise reaches `τ_c + δ/(1−ρ) + TTL/(1+ρ)`, while the new primary B, promoted
  at `τ_p ≥ τ_c`, then renewing at `τ_r(B) ∈ [τ_p, τ0)` (a keepalive to B, then one to A within A's window), has
  `E_B = τ_r(B) + TTL/(1+ρ)`, up to `δ/(1−ρ)` below the promise. B's expiry pass can revoke the lease, with B's
  current claim, before it. A bug in our fix, not upstream: no `issues/` entry (coordinator, 2026-12-07). Found
  writing stage B's ghost (`lease-timing-s5.md` §10, the renewal row).
- **Evidence.** The fork's `TestLessorRenewKeepsPromoteExtension` (`server/lease/lessor_promote_renew_test.go`,
  `834e719` on `lease-fix3/2026-12-07`), at `102a12b5d8`:
  ```
  lessor_promote_renew_test.go:63: remaining after Promote(5s): 14.99999924s; after Renew: 9.99999972s
  lessor_promote_renew_test.go:65: Renew lowered the expiry below Promote's: remaining 14.99999924s after Promote(5s), 9.99999972s after Renew
  --- FAIL: TestLessorRenewKeepsPromoteExtension (0.00s)
  ```
- **Fix** (approved in principle, coordinator-E #90 7469179336). While primary, `Renew` keeps
  `max(old expiry, now + TTL)` (`Lease.refreshKeepLater`, `8604c13`, branch `lease-fix3/2026-12-07` of
  upamanyus/etcd, off `lease-fix2`). With it the test passes, and so do the lease unit tests
  (`go test ./lease/...`), the three S4 reproductions (`TestLeaseRenewAcknowledgedByStaleLeader`,
  `TestLeaseRevokedByStaleLeaderAfterRenewal`, `TestLeaseTimeToLiveNotFoundAtStaleLeader`, gofail build), the
  lease e2e subset (`-run 'TestCtlV3Lease|TestLeaseGrant|TestLeaseRevoke|TestLeaseKeepAlive|TestLeaseTimeToLive|TestLeaseLeases'`,
  15 tests, `ok` in 310s), the lease integration tests (`./integration -run 'TestV3Lease|TestLease'`, `ok` in 124s)
  and this workload's fault test (`LT_FAULT=1`, 6 cycles, 0 early removals, 76s). The pin
  stays at `102a12b5d8` until it moves with the rest of S5.

### 2026-12-07: design gap: an auth-off granting cluster's KV service is vacuous, so the cache's KV proof would be too

- **Finding** (a read-only trace on `lease-scw-proof/2026-12-06`, prompted by the scw track's caveat): with auth off at
  `lm = .revocable` no client can build a KV atomic update. `kvShareInv` holds the client's half of `γk.st` under
  `kvShN ⊆ kvN`, which a client update's mask excludes. `clusterStartDC` gives such a cluster `True`, not `etcdKV`, and
  `kvSt_client_lg`/`kvAu1G_lg` refute any client update at `lg = true`. So Put, Delete, writing Txns and linearizable
  Ranges are unsatisfiable, and reads say only "the range of some σ". This is by design, under the user's ruling (C) of
  2026-11-03 ("a granting cluster makes no claim about etcd's KV service"). No dist workload until class T ran KV
  operations auth-off at `.revocable`.
- **Why it matters.** The cache workload exists to test exactly that cluster's KV service, so its KV-dependent proof would
  hold vacuously.
- **Proposed** (#90 7469921259): move `kvShN` out of `kvN` and hand clients `kvShareInv` at the cluster's start. A
  client's update lends its half, the server fires it, and the server opens the share itself only for grants and
  revocations. It is inside the proved server, so it adds no trust. It changes `Serve_dist`'s auth-off claim at
  `.revocable` from vacuous to real.
- **Decision.** Pending coordinator-E (it reverses ruling (C) for granting clusters). Until then the scw track's
  KV-dependent proofs stop.

### 2026-12-07: S3's statement texts approved by Frans and Upamanyu

- **What.** S3's packet (`notes/lease-timing-s3-packet.md` @ `5f68378224`): (1) form B,
  `etcdClockEnvAssumptionWhen (∃ w ∈ d.workloads, w.kind = W64 11)` in `etcd_robust` and `etcd_robust_nocrash`
  (every existing deployment keeps its meaning); (2) `0 < sint.Z mono` with the wall clock in Go's window, ρ = 1/10;
  (3) `TopLevelDefs.lean`'s `Workload.maxTTL`/`writers` and `deploymentLit`'s `MaxTTL:`/`Writers:`, verbatim.
- **Decision.** Frans approves all three as proposed (etcd-grove-03, #90 7468419445). Conditions: they land with S5
  and the land request quotes them; any change to these texts, including (e)'s header paragraph and docstrings,
  goes back to him through etcd-grove-03; `Clock.interim_readingDrift_law` must not land, and the land request shows
  it gone from every path, with the collection's baseline as evidence. Upamanyu OKs the same three (coordinator-E, #90 7469086482); everything lands with S5, after the Perennial clock
  change and the `lease-fix2` pin.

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
- **Fault test, unfixed pin** (`a86c6b48653c`; coordinator's follow-up, same day). `TestFaultStaleLeader`
  (`LT_FAULT=1`): members as processes with warn-level etcd logs; leadership moved to member 0, which is
  SIGSTOPped 3 s per cycle (TTL 1-2 s); machines talk to members 1 and 2 only. Sizes only (driver
  unchanged): `RunSized` takes the key count and the idle bound; fault mode uses 40 keys, idle ≤ 10 ms
  (renewals about every second), rounds of 1500 operations per machine checked one by one. `Model` gains a
  per-key `Partition` (sound by compositionality): the earlier 53-cycle run was OOM-killed (kernel log:
  32.9 GB RSS, porcupine on one unpartitioned history). Instrumentation (test only): the caches' entries
  copied after each operation, and a watch of the ownership keys' deletions with their previous lease: an
  **early removal** is a deletion under a lease a cache still owned, its deadline not passed.
  - 40 caches, 4 writers: 25 cycles, 0 early removals, every round linearizable (a first version counted a
    Release's own Revoke as early; fixed by marking the copy released before the Revoke).
  - 1 cache, 4 writers (fewer leases granted and left to expire, so the owned leases are not queued behind
    hundreds of others in the stale leader's revocations): run A **failed in cycle 10: assertion 2 in Renew**
    (`KeepAliveOnce` answered TTL ≤ 0 before the deadline), just after member 0 resumed; cycles 0-9 had 0
    early removals. Run B: 25 cycles, 0 early removals, passed.
  - Reading: in 60 instrumented cycles the watch never saw an ownership key deleted early, so the stale
    leader's revocation never hit a served lease; the one failure is a renewal answered "not found" with the
    lease's key still in place, most likely the follower forwarding the KeepAlive to the resumed ex-leader
    (`issues/etcd-lease-renew-stale-leader.md`'s and `...-timetolive-stale-leader-not-found.md`'s path), not
    a revocation. Not a gap in the workload's checks: no stale revoke of a served lease occurred to catch.
    Open: why the revocation path does not fire here (S4's reproduction: TTL 5 s, 8 s pause, all leases
    renewed through the new leader); the next sizes to try are S4's (TTL 5, pause 8 s).
  - Follow-up runs (1 cache, 4 writers, 40 keys; the schedule from the environment: `LT_FAULT_TTL`,
    `LT_FAULT_PAUSE`, `LT_FAULT_OPS`, `LT_FAULT_CACHES`, `LT_FAULT_CYCLES`):

    | etcd | schedule | cycles | early removals | outcome |
    |---|---|---|---|---|
    | pin | short (TTL ≤ 2, 3 s stop), run C | 10 | 0 logged | **failed, assertion 2 (owner Put: `k/own` lost its lease)** |
    | pin | S4 (TTL ≤ 5, 8 s stop), rounds of 1500 | 25 | 3 (cycle 15) | passed |
    | pin | S4, rounds of 20000 | 25 | 0 | passed |
    | pin | S4, rounds of 20000 | 25 | 0 | passed |
    | fix2 `102a12b5d8` | S4, rounds of 20000 | 25 | 0 | passed |
    | fix2 `102a12b5d8` | short | 25 | 0 | passed |

    Assertion 2 on the pin, short schedule: 2 failures in 3 runs (A: Renew, C: owner Put). The S4 run's 3
    early removals were not caught: the round's operations had ended (rounds of 1500 operations last a few
    seconds; the next round uses fresh keys), so no writer wrote and the cache touched none of the three keys
    before their deadlines. Longer rounds (`LT_FAULT_OPS=20000`, about a minute, spanning several cycles)
    keep the machines on the same keys across stops. The fixed fork runs with `etcdstart`'s configuration
    unchanged (`LeasePromoteExtension` zero means its 1 s default), in a scratch copy whose `go.mod`
    replaces etcd by a clone of `lease-fix2/2026-12-06`.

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
- **Defect.** No such bound on the target stock-ext4 configuration: chronyd sets `CLOCK_MONOTONIC`'s rate through
  `ADJ_TICK | ADJ_FREQUENCY` (±10%) and slews at up to its default `maxslewrate` (83333 ppm), and the stock-ext4 configuration's
  chrony.conf sets none; the kernel bounds no rate below about 22% (`examples/clockdrift/doc.go`, with
  measurements, citations and what is assumed).
- **After.** `rhoPpm = 100000` (chronyd's range on the stock-ext4 configuration as configured; the other clauses assumed), margin
  222223 ppm: a client relies on a 10 s lease for about 7.78 s of its own clock. The stock-ext4 configuration is not changed.
- **ρ is one named constant.** `drift_chain` is margin-free (`GooseLang/Ext/Clock/DriftLemmas.lean`), so
  a tighter ρ later (a slew cap on the stock-ext4 configuration, or a measured bound) is a one-line change of the constant and of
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
