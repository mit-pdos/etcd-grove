# S5 design: the lease-timing proof (etcd-grove#90), draft for review

A design note: coordinator-E OK'd its shape (#90 7460573631) with the fixes folded in below. It depends on S2's clock (the
global reading log, 7460445850), S3's drift condition (`DriftOk`, 7460436798) and the S4 fork fixes (whose
diffs decide the revoke part, §5).

## 1. What the proof must show

A client panics "lease gone before its client-side deadline" only if a check at `t2 < deadline` finds the
lease or a key missing. Show this is impossible: if the lease was revoked (by expiry) and the revoke was
applied before the check's read, then `t2 ≥ deadline`.

## 2. The argument, as one pure lemma over the reading log

The log (S2) lists every clock reading `(machine, boot, value)` in execution order; covered executions
satisfy `DriftOk ρ` on every prefix (S3). In a failing run the log contains, in this order:

1. `i0`: the client's `t0`, read before it sent the Grant (or the KeepAlive);
2. `ia`: the **anchor**, a reading by the lessor's machine `(m, b)` when it applied the grant (or the
   renewal, or `Promote`), after the request arrived, so `ia > i0`, with the lease's expiry set to
   `value(ia) + TTL` (`Promote`: `+ TTL + ET`, more);
3. `in`: the reading by `(m, b)` at which `Lease.expired` held, `value(in) ≥ value(ia) + TTL`;
4. `i2`: the client's `t2`, read after the reply of a read that saw the revoke applied, so `i2 > in`.

**Lemma `drift_chain`** (pure; `ℚ`): if `DriftOk ρ log`, `i0 < ia < in < i2`, `ia` and `in` on one
`(machine, boot)`, `i0` and `i2` on one `(machine, boot)`, and `value(in) − value(ia) ≥ TTL`, then
`value(i2) − value(i0) ≥ TTL·(1 − ρ)/(1 + ρ)`. It names no margin. A separate lemma `margin_ok` says
that `margin ≥ 2ρ/(1 + ρ)` gives `TTL·(1 − ρ)/(1 + ρ) ≥ TTL·(1 − margin)`, i.e. `t2 ≥ deadline`. So a
change of ρ (pending Upamanyu: 500 or 1000 ppm) re-checks only the constant.
*Proof:* from `τ`: `τ(in) − τ(ia) ≥ TTL/(1 + ρ)` (leader's upper drift); monotone `τ` gives
`τ(i2) − τ(i0) ≥ TTL/(1 + ρ)`; the client's lower drift gives `t2 − t0 ≥ (1 − ρ)·TTL/(1 + ρ)`.

No clock is compared with another machine's: only the order of the log links them, and that order is
the execution's causality.

## 3. Ghost state the proof needs (S2/S3 provide the first two)

- **Log fragments** (S2): `readingAt i r`, persistent: entry `i` of the log is `r`; and `logLb n`,
  persistent: the log has at least `n` entries.
- **`time.Now` under the assumption** (S3's transfer, as `Fs.EnvAssumption`'s `fsSemWithS`):
  `{ logLb n } time.Now() { v. ∃ i, ⌜n ≤ i⌝ ∗ readingAt i (me, boot, v) ∗ logLb (i + 1) ∗ ⌜DriftOk ρ log'⌝ }`
  for every prefix `log'` the reader can name. Only the consumer of `drift_chain` (the client's check)
  needs the `DriftOk` fact; every other reader uses the first three conjuncts.
- **Causality in the requests:** a request carries `logLb (i0 + 1)`, persistent, from the client's
  `t0` through gRPC, raft's proposal and its apply (the proposal's ghost payload, as request receipts
  are carried today). The anchor reading then has `ia ≥ i0 + 1`.
- **Per-lease anchors** in the lessor's invariant (`lessorMu`, beside `leaseMeta`): for a live lease
  `id` and every client claim `(i0, t)` issued for it (a persistent `leaseClaim id i0 t`, minted by
  the grant's or renewal's reply), while the lessor is primary on `(m, b)`: some `ia > i0` with
  `readingAt ia (m, b, a)` and `expiry ≥ a + t`. Today `leaseMeta` holds `expiry` unconstrained; this
  is the constraint.
- **Revoke witness:** a revoke by expiry carries `goneAfter id in` (a reading `in` on `(m, b)` with
  `value(in) ≥ expiry`), into the store's history, so a read that sees the lease or its keys gone gives
  the client `goneAfter id in` with `in` before its `t2`.

## 4. Each lessor operation against the anchor invariant

| operation | effect on expiry | why the invariant holds |
|---|---|---|
| `Grant` (apply, primary) | `refresh(0)`: `now + TTL` | the apply's `Now` is the anchor; `ia > i0` by the request's `logLb` |
| `Grant` (apply, not primary) | forever | no primary clause |
| `Renew` (primary) | `now + TTL` | new anchor for the renewal's claim; earlier claims: expiry only grows, since `now` ≥ earlier anchors on the same clock, monotone within a boot by `DriftOk` |
| `Promote` | `now + TTL + ET` for every lease | **depends on the window-2 fix** (§5). Grants are raft entries, so their claims' `i0` precede the `Promote` reading in the log. Renewals are not: a `Renew` on the old primary is ordered with the new primary's `Promote` reading only by real time, so a claim with `i0` after that reading can be minted while the old lessor still acts as primary. The anchor exists only if the fix makes that order causal (renewals through raft, or a renewal reply that carries a log fact from the current primary); a leadership check alone does not, under arbitrary pauses |
| `Demote` | forever | primary clause dropped; `expired` never holds |
| checkpoints | `remainingTTL` persisted | **off, as a fact of the Go code**, not a premise: the member program (`examples/etcd/dist/server`) builds its gate with `features.NewDefaultServerFeatureGate`, where `LeaseCheckpoint` is `Default: false`, so `EtcdServer` never calls `SetCheckpointer`. `InvLessor`'s `lessorExtra` already carries `cp = nil` from that code |
| `Lease.expired` | reads `Now`, compares with expiry | yields `goneAfter id in` when true (retires `Lease.expired.wp_proof`'s axiom) |
| revoke apply | deletes lease and keys | by expiry: carries `goneAfter`, see §5 |
| client `Revoke` (the workload's own) | deletes lease and keys | the workload clears `timed` before sending it (`leasetiming.revoke`), so such a lease leaves the timing checks. The proof takes this from the client's own state, never from `goneAfter` |

Clocks reset at reboot: an anchor names its `boot`; a restarted member is a new `(m, b')`, never primary
for a lease until `Promote`, which re-anchors. `ttl` is the granted TTL (after `minLeaseTTL`).

## 5. What depends on the S4 fixes

- **Window 1** (a stale leader's revoke, forwarded and committed after a new leader re-anchored): the
  revoke's `goneAfter` is on the old `(m, b)`, while the client's live claim is anchored on the new
  primary. The anchor invariant cannot give `drift_chain`'s premises. The fix decides the proof: with
  "a revoke carries its proposer's term and is ignored when applied in another term", the apply checks
  the term, and an applied revoke's `goneAfter` is on the primary of the term that applied it, which
  holds the live anchors. **The revoke spec is written after that fix.**
- **Window 2** (a renewal acknowledged by a stale leader through `leasehttp`), generalised by
  coordinator-E's review: **any** renewal concurrent with an election, direct or forwarded. The anchor
  is minted on a lessor that is no longer primary, and `Promote`'s row (§4) needs the claim's `i0`
  before the new primary's reading. Only a fix that makes that order causal serves the proof (renewals
  through raft); `ensureLeadership` alone checks leadership at one instant, and a pause after the check
  defeats it.
- **Window 3** (`leaseTimeToLive`'s not-found arm before `Demoted()`): the client's check reads
  "not found" without a revoke; the fix makes a not-found answer carry `goneAfter` (or an error).
  `leaseTimeToLive`'s names-only axiom is replaced by a proof that gives it.
- The new-leader variant of window 3 (commit-index lag after an election, not reproduced): shown
  impossible by the anchor invariant (an un-promoted leader has expiry forever, so `Lookup` gives
  `Demoted()`), or added to S4 if the proof cannot.

## 6. Order of work

1. `drift_chain`, `margin_ok` and `DriftOk`'s pure lemmas (needs only S3's definition; `ℚ`).
2. With S2, right after 1 (the riskiest step, new in kind): `time.Now`'s transferred spec under
   `Clock.EnvAssumption` (S3), the `DriftOk` fact for every prefix the reader can name, as
   `Fs.EnvAssumption`'s `fsSemWithS`.
3. `logLb` through the request path (gRPC → proposal → apply): the largest piece; reuses the
   request-receipt plumbing.
4. The anchor invariant in `InvLessor`, `Grant`/`Renew`/`Promote`/`Demote`/`Lease.expired` re-proved.
5. After the S4 fixes: revoke, `leasehttp` renew, `leaseTimeToLive`.
6. The workload's specs (`Work` and the steps) and `RunLeaseTiming` in `MainReady`, the wiring's Lean
   side; land with the fixes.

Each new or changed spec gets its ledger entry first (`notes/specs-only/ledger.md`), and the remaining
axioms are tracked in `etc/tcb-collections/lease-timing.txt` from the first Lean commit.

## 7. Rulings since the design (#90)

- **The fixes** (coordinator-E, 7460809385): fork `upamanyus/etcd` `lease-fix/2026-12-06` = `ddf6873d5b`,
  one commit on the pin; the pin moves with S5. Window 1: expiry revokes are proposed as a `MsgProp`
  tagged with `leaseTerm` (the term whose empty entry's apply ran `Promote`), appended only by the
  leader of that term, never forwarded. Window 2: `leaseRenewAsLeader` = `Renew`, then
  `confirmLeadership(leaseTerm)` (a ReadIndex after the refresh, and still leader of that term), then
  the acknowledgement; the peer handler calls the same. Window 3: `leaseTimeToLiveAsLeader` confirms
  leadership before the lookup (`ErrLeaderChanged` otherwise), which also covers the commit-lag
  variant. `lessor.Renew` re-checks expiry under `le.mu`. A second `Promote` in one leadership (an
  older term's empty entry applied while this member leads) is possible: the invariant says so, and
  between the two `leaseTerm` names the older term (renewals refused, revokes ignored).
- **Window 2 stays the ReadIndex fix** (7460852988): no raft-log fallback, since the code does not
  change to make the proof easier. The proof's cost is **S5a**, a raft sub-stage, in this order:
  - (b) a generic monotone knowledge payload on `Protocol/`'s ghost, carried ack → vote → win, with
    the existing results instantiating it trivially and their statements unchanged;
  - (a) `readOk` widened in its post with `isLeader γ id T` and the confirmation; `MsgProp.Term`'s
    premise becomes "Term 0, or a local proposal in the proposer's term", over `isLeader_unique`;
  - (c) `isLeader` tied to `Status`/`SoftState` by proved specs.

  The plan for (b) is posted before any edit, and `Protocol/` is reopened only after coordinating
  with raft's owners.
- **Order:** `drift_chain`/`margin_ok` (done: `GooseLang/Ext/Clock/{Drift,DriftLemmas}.lean`, only
  Lean's axioms), the transferred `time.Now` spec (on S2's pin branch), then S5a, then the lessor.
- **Scope limit: no membership change** (coordinator-E, 7460991194). S5a's `win_know` holds in raft's
  static mode (`γ.reDyn = none`), so the lease-timing result covers deployments without membership
  change, which is etcd_safe's dist today. When membership change comes into etcd_safe (#84's
  deferred item), the dynamic-mode `win_know` (doom-style witnesses, `rqRecOk_confirm_dyn`) is a named
  gap to close. S5a's plan (`notes/lease-timing-s5a.md`) is OK'd as design (C); its gates add
  `etc/gen-link.py --check` for raft's and RaftTla's Links.

## 8. Re-plan without raft changes: log epochs (2026-12-06, after Upamanyu's ruling, #90 7461385912/7461396759)

S5a is on hold (no edit to `Protocol/` was kept; the stopped attempt's diff is not on the branch). The
argument is restated over the committed log, with epochs, not leaders. An epoch is the term `T` of the
committed empty entry `e_T` whose apply ran a `Promote` (`leaseTerm`).

**Windows 2 and 3 (renewal, TimeToLive): the chain.** A renewal on member A in epoch T is acknowledged
after `confirmLeadership(T)`. Its links:

1. Client `t0` → the renewal's reading `r` on A: the request carries `logLb` (§3).
2. Before calling `LinearizableReadNotify`, A records `(T, logLb (r+1))` in the lease's own invariant, and
   takes a persistent snapshot of the promotion records that exist then. Each promotion record of an
   epoch `T′` carries `isCommittedLogLb l` with `e_T′ ∈ l`: the promoter applied `e_T′`, so it holds
   the committed entries' bound.
3. **No exact snapshot at the read point is needed.** `LinearizableReadNotify` takes
   `committedAtLeast γr c`, whose second disjunct is any committed raft log at least `c` long held by
   the caller (InvRequest.lean:2138), and returns `readIndexOk γr c`, i.e. applied ≥ `c`. So every
   promotion record of a later epoch that existed before the call is applied when it returns. That is
   exported linearizability.
4. **The check, a fork tweak:** after the wait, fail if an entry of term above T was applied. Today the
   check reads `raftStatus`, whose spec says nothing. The exact diff: keep the largest applied term in
   `applyEntries` (`s.appliedMaxTerm`, set beside `s.setTerm`, **before** `setAppliedIndex`, so the
   applied ghost never runs ahead of it), and in `confirmLeadership` replace the `raftStatus` test by
   `if s.appliedMaxTerm.Load() > term { return lease.ErrNotPrimary }`. A maximum, not `s.Term()`, so
   the check needs no law that terms are monotone along the committed log (raft exports none:
   `isCommittedLogLb` has `mono`/`agree`/`nil`).
5. So no later epoch's promotion record existed before the call. Every later promotion is created after
   A's record, sees it, and records `logLb (r+1)`. Its reading `p > r`, which is `drift_chain`'s link.

**The gap: two members in one epoch.** coordinator-E's re-promotion case (7460809385) is exactly this.
Member B, already leader of `T2 > T`, applies `e_T` late with `isLeader()` true, so it `Promote`s with
`leaseTerm = T`, while T's leader X has `leaseTerm = T` too.
- A renewal on B in epoch T must fail. Otherwise X's lessor (epoch T) can expire the lease and its
  revoke applies in epoch T, against a claim anchored on B.
- In Go it does fail: B's ReadIndex, as leader of `T2`, waits for `T2`'s first entry to commit
  (`committedEntryInCurrentTerm`, proved inside raft), so after the wait B has applied an entry of term
  `T2 > T`.
- The proof cannot get this from the committed log alone. What is exported (`readStateOk`: a committed
  log as long as the one at the request) says nothing about B's own term. With the `raftStatus` check,
  the same gap appears as `Status`'s missing meaning.
- **The smallest raft-side fact** that closes it: an exported, proved law of the read API, with no
  `Protocol/` ghost change. A `ReadState` served for a request made while the node's last `Ready` had
  reported `SoftState{Lead: self}` in term T2 covers an entry of term ≥ T2. It is stated over
  `softStateIs` and the read context, proved from `committedEntryInCurrentTerm` and the read records.
- **Or a server change instead:** `Promote` only at the apply of this member's own first entry of its
  leader term (recorded when its `Ready` reports leadership). The proof then needs "one leader per
  term" from raft, which is the same kind of fact.

**Window 1 (revoke by expiry), without termed proposals.**
- A `MsgProp` with a term set needs `node.Step`'s premise widened, and its no-forwarding argument needs
  "this member was leader of T", which is a raft change.
- **Log-only alternative:** the revoke entry carries its proposer's epoch, and apply ignores a revoke
  whose epoch is not the log's epoch at that point (the term of the last applied empty entry; every
  member computes the same). A forwarded revoke lands after `e_T′` and is ignored; one that applies
  precedes every later `Promote`.
- The cost is a field in `InternalRaftRequest` (internal log format; old members ignore it, so a mixed
  cluster could diverge during a rolling upgrade).
- It has the same gap as above: a revoke decided by B in epoch T is ignored only if it lands after
  `e_T2`, which holds because B is leader of T2, the same raft fact.

## 9. Against the approved fix design `lease-fix2/2026-12-06` (#90 7462135457): supersedes §5 and §8

The design: primacy is a log entry (`LeasePrimary{id}`; `Promote(D)` when a member applies its own claim);
a revoke carries its claim and is skipped at apply unless that claim is the latest there; the primary
confirms every δ/2 (`c := time.Now()`, then `LinearizableReadNotify`, then `confirmedAt := (claim, c)` if
its claim is still the latest applied); renewals, local and forwarded, are acknowledged only with
`now − c ≤ δ` under the current claim; `δ = D(1−ρ)/(1+ρ)`. No raft fact beyond exported ReadIndex
linearizability and the committed log's order, so S5a is dropped (its notes, `lease-timing-s5a.md`,
are history).

**The chain** (`drift_chain_confirm`, `GooseLang/Ext/Clock/DriftLemmas.lean`, proved; Lean's axioms
only). The client reads `t0` before the renewal's reading `r` on primary A (claim k); A acknowledged with
`r − c ≤ δ` (same boot); a newer primary B promotes at `p`, after `c` in the log, with expiry `p + TTL + D`,
and B's lessor expires the lease at `n ≥ p + TTL + D`; the client reads `t2` after the revoke. With
`δ·(1+ρ) ≤ D·(1−ρ)`, the real-time bounds give `τn − τr ≥ TTL/(1+ρ)`, so `(1−ρ)·TTL ≤ (1+ρ)(t2 − t0)`, which
is `drift_chain`'s conclusion, and `margin_ok` gives the client's deadline. At ρ = 10% and D = 10 s,
`δ = 8 181 818 181 ns` is the largest that meets the premise (checked by `decide`). A renewal under the
same primary is `drift_chain` itself (anchor `r`, expiry `r + TTL`).

**The `confirmedAt` invariant, as the proof gets it.** Not "no newer claim was committed before `c`": a
newer claim may commit before A's read while its promoter, lagging, promotes only after it. What holds:
*every promotion under a claim newer than k reads its clock after `c`*. Mechanism (the lease's own
invariant, outside raft):
- A, after reading `c` and before calling `LinearizableReadNotify`, records `(k, logLb (c+1))` and takes
  a persistent snapshot of the promotion records that exist then. Each carries `isCommittedLogLb l` with
  its claim in `l`, since its promoter applied it.
- `LinearizableReadNotify` takes those bounds as `committedAtLeast` (its second disjunct,
  InvRequest.lean:2138) and returns `readIndexOk`, so they are applied by the time it returns, and A's
  check (latest applied claim is k) rules out every newer one among them.
- Every later promotion is created after A's record, sees it, and records `logLb (c+1)`: `p > c`.

**Revokes.** The apply-side check means a revoke applied in claim k's span (after k's entry, before the
next claim's) was proposed under k, hence by k's primary, whose lessor holds every anchor of the span:
grants applied in the span (anchored at their apply on the primary), renewals acknowledged under k
(anchored at `r`), and its own `Promote`. The proof needs, from the server: "the latest applied claim at a
log position" as a function of the committed log (every member computes the same), and a revoke's claim
field read at apply.

**Server-side facts to state** (specs over the fork's new code, no raft change):
- `confirmedAt`'s invariant above;
- the renewal check reads `confirmedAt` and the clock, under the current claim;
- `Promote` at the apply of the member's own claim, with `D` (not the election timeout), carrying its
  promotion record;
- the revoke's claim field and the apply-side skip;
- `TimeToLive`: a found answer within the window, and not-found only after a fresh read.

The fix's diff decides the exact names; this section is rewritten against it when it comes.

## 10. S5 as Iris invariants and atomic updates (supersedes §2, §3 and §9's chain; #90 7462407960, 7462423455)

Upamanyu's direction: no reasoning about traces in the lease proof. Use invariants and atomic updates,
as Grove's leases do; linearize at the clock read, with a prophecy only where something is still
undecided there.

### The clock: real time in the semantics, as Grove's

Grove keeps the global time in the semantics' global state (`groveGlobalTime`, Perennial
`GooseLang/Ext/Grove/Specs.lean:55`): its authority `ownTime` sits in the state interpretation, with a
persistent `isTimeLb`, and `GetTimeRange`'s spec hands the caller `ownTime t` in an atomic update at the
linearization point (`Spec/github_com/mit_pdos/gokv/grove_ffi/GetTimeRange.lean`). Do the same for S2's
clock. Then the transfer needs neither execution-dependent initial ghost state nor a prophecy.

- **S2 (`clockExt`):** the global state gains the real time `now : ℚ`. A `time.now` step picks `τ' ≥ now`,
  sets `now := τ'`, and records `τ'` with the reading (a new field `real` of `ClockReading`). The program
  cannot observe it, so its behaviour is unchanged.
- **S3:** `DriftOk` becomes a **step condition**: a reading `(v', τ')` and the previous reading `(v, τ)` of
  the same machine and boot satisfy `(1−ρ)(τ'−τ) ≤ v'−v ≤ (1+ρ)(τ'−τ)`. It is local and prefix-closed.
  `clockLog` stays, for the statement only.
- **The same executions are covered.** A trace that admits a labelling (the earlier whole-trace form) is an
  execution of the new semantics: choose `τ'` as the labelling. Conversely, the recorded `τ`s are a
  labelling, since bounds on consecutive pairs add up to the bound on any pair (the condition is linear).
- **Real time is `ℚ`:** integer nanoseconds would strengthen the assumption (`Drift.lean`'s header).

### The Iris spec of the clock

- `ownRealTime τ` is the authority, in the state interpretation; `realTimeLb τ` is persistent.
  `machineClock m b (v, τ)` is machine `m`'s last reading in boot `b`: exclusive, held by the machine's own
  invariant, given at boot.
- `time.Now` is logically atomic. At the read, the caller's atomic update gets `τ'` and `v'` with `τ ≤ τ'`
  against the global `ownRealTime τ`, and the drift bounds against `machineClock`'s previous reading. It may
  update its own invariants there, its linearization point, and it gets `realTimeLb τ'` back.
- **The transfer** (one lemma, as `fsSemWithS`) shows covered executions meet this spec. It is the only place
  `DriftOk` and `clockLog` appear.
- `drift_chain`'s algebra stays, as pure lemmas over `ℚ` (ρ, δ, D, margin). Its log-index form
  (`drift_chain` and `drift_chain_confirm` over `Reading`) is retired once the ℚ lemmas exist.

### The lease proof's ghost state

- **The lessor's invariant, per live lease:** a real-time expiry lower bound `E`, the lessor's `expiry` field
  read through its machine's clock: from the anchor reading `(v_a, τ_a)`, `E = τ_a + (expiry − v_a)/(1+ρ)`.
  It also holds the **promises** issued for the lease (persistent `leaseValidUntil id X`), each with `X ≤ E`.
- **A revoke's apply** (once the apply-side claim check passes) happens only when real time is past every
  promise of the lease. The deciding reading `n` had `τ_n ≥ E ≥ X`, and the global time only grows, so the
  invariant can retire the promises and the lease's keys go.
- **The client:** its `t0` read gives `(v0, τ0)` and `realTimeLb τ0`, which the request carries. At the `t2`
  read, if `t2 < t0 + TTL(1−margin)`, then `τ2 < τ0 + TTL/(1+ρ) ≤ X` (a pure lemma: margin ≥ 2ρ/(1+ρ)). So the
  lease was not revoked when its read was served, and the check holds.

### Each operation: its linearization point, and what is still undecided there

| operation | clock read = linearization point | undecided at the read | how it is handled |
|---|---|---|---|
| grant apply on the primary | `refresh`'s `Now`: `E := τ + TTL/(1+ρ)` | the reply | promise `X = τ + TTL/(1+ρ)` minted at the read; `τ ≥ τ0` by the request's `realTimeLb` |
| renewal on primary A | `Renew`'s `Now` (`r`): `E := max(E, τ_r + TTL/(1+ρ))` (**pending the pin move to `lease-fix3/2026-12-07`**; at `102a12b5d8`, `E := τ_r + TTL/(1+ρ)`, which is wrong: below) | whether it is acknowledged (`r − c ≤ δ`, decided later against `confirmedAt`) | **no prophecy**. The promise `X = τ_r + TTL/(1+ρ)` is minted at the acknowledgement, from `τ_r` recorded at `r`. It holds from `r` on: A's `E` covers it, and a later primary's covers it through the confirmation's fact (below), **provided no later `Renew` lowers that primary's `E`** |
| confirmation | the `c` read, before `LinearizableReadNotify` | whether the check passes | at `c`'s atomic update, A registers `(k, τ_c, S)` in the promotion invariant, with `S` the promotion records existing then. After the read, `S`'s records are applied, so a passing check excludes the newer claims in `S`. Any other newer promotion is created later, when global time is already ≥ `τ_c`, so its `τ_p ≥ τ_c` |
| `Promote(D)` (own claim applied) | its `Now`: `E := τ_p + (TTL + D)/(1+ρ)` for every lease | nothing | the promotion record `(claim, τ_p)` is created at the read. For every registered confirmation of an older claim, `τ_p ≥ τ_c`, so `E ≥ τ_c + (TTL+D)/(1+ρ) ≥ X` for every promise acknowledged under it (a pure lemma: `δ/(1−ρ) ≤ D/(1+ρ)`) |
| expiry pass (`Lease.expired`) | its `Now` (`n`), finding `v_n ≥ expiry` | whether the revoke it proposes applies (the apply-side claim check) | **no prophecy**. `τ_n ≥ E` is recorded at the read, persistently, on the revoke request. The apply uses it only if the claim check passes; a skipped revoke changes nothing |
| `TimeToLive`, found | the answer's `Remaining` read | whether the window check passes | the reported TTL is a lower bound on the lessor's `E`; no client promise is needed |
| `TimeToLive`, not found | the fresh confirmation's `c` | as for the confirmation | as for the confirmation, plus "not found under claim k after a confirmed read means revoked" |

**The renewal row's gap (2026-12-07, found writing stage B's ghost; #90).** `waitLeaseAckWindow` acknowledges a
renewal with the current confirmation, which may have read before the renewal (`c < r ≤ c + δ` on A's clock), so
a promise A acknowledges reaches `X ≤ τ_c + δ/(1−ρ) + TTL/(1+ρ)`. A later primary B (claim applied after A's
confirmation, so `τ_p ≥ τ_c`) covers it at its promotion, `E_B = τ_p + (TTL + D)/(1+ρ)` (the Promote row). But at
`102a12b5d8` B's own `Renew` sets `E_B := τ_r(B) + TTL/(1+ρ)`, dropping `D`: with `τ_p ≤ τ_r(B) < τ0 ≤ τ_r(A)` (a
keepalive to B, then one to A within A's window), `E_B < X_A` by up to `δ/(1−ρ)`, and B's expiry pass can revoke
the lease, with B's current claim, before `X_A`. Deterministic evidence at the lessor: the fork's
`TestLessorRenewKeepsPromoteExtension` (remaining 15 s after `Promote(5s)`, 10 s after `Renew`). Fix (approved in
principle, coordinator-E #90 7469179336): while primary, `Renew` keeps `max(old expiry, now + TTL)`
(`Lease.refreshKeepLater`, fork branch `lease-fix3/2026-12-07`, `8604c13`); the pin moves with the rest of S5.
With it every primary's `E` only grows from its promotion's while it is primary, so the chain holds across
successive promotions: a promise acknowledged under claim `k'` is at most `τ_c + δ/(1−ρ) + TTL/(1+ρ)` for a
confirmation with `τ_c ≤ τ_p` of every later promotion, each of whose `E` stays at least `τ_p + (TTL+D)/(1+ρ)`.
The lessor's invariant keeps the anchor of the expiry it keeps (a `Renew` that keeps the old expiry keeps its
anchor).

So **no prophecy is needed.** Every value decided after a read (an acknowledgement, or whether a revoke
applies) uses only facts recorded at that read, and they stay true. If the fix's code reads the clock
anywhere else, this table is revisited against the diff.

### What changes in the plan

- **S2 (Perennial, S2's agent):** real time in `clockExt`'s state and in `ClockReading`; the atomic
  `time.Now` spec. To be proposed to coordinator-E and S2's agent.
- **S3:** `DriftOk` as the step condition; `Clock.EnvAssumption` and its transfer.
- **S5:** the lease invariants above, over the fix's code. The pure ℚ lemmas replace the log-index ones.

## 11. Stage A (2026-12-06): the interim clock spec, and the lease's real-time expiry, first slice

S2 is not ready; the lease proof starts against an interim, axiomatized clock spec that S2's will replace.

### What was done

- **Clock vocabulary**, `GooseLang/Ext/Clock/RealTime.lean`, with **S2's names and shapes** (Perennial branch
  `lease-clock/2026-12-06` @ 195c7a6bd, `GooseLang/Ext/Clock/Specs.lean`; matched at the coordinator's request so
  that the swap to S2 is a Link change): `ownRealTime τ` (authority over the sorted list of real times),
  `realTimeLb τ` (persistent), `machineClockLb r` (this boot's clock has read at least `r`; a `monoNat`),
  `machineReadingAt n (mono, τ)` (this boot's `n`-th reading: **persistent**, a `monoList` index; no exclusive
  per-machine fragment). Real Iris ghost state as S2's; only the ghost names are opaque (`interim_*`, functions
  of the machine's local ghost state). Laws proved as S2's: `realTimeLb_valid`, `ownRealTime_lb`,
  `realTimeLb_le`, `machineClockLb_min`, `machineReadingAt_agree`. Pure: `rho = 1/10`, `driftOk x y`,
  `clockDriftStep` (S3's step), `clockPairOk` (the pair in real-time order), `reachBound x m = τ_x + (m −
  v_x)/(1+ρ)` (`reachBound_le`, `reachBound_le_pair`), copies of S2's `subMonoOf`/`nanoOf` with their
  `int64` lemmas (`subMonoOf_nonpos`, `sint_sub_pos`). `readAU r Q`: S2's `wp_clockNowAU` update (reading
  `mono ≥ r`, its index `n`, `machineReadingAt n (mono, τ')`, the previous reading with `v ≤ mono`, `τ ≤ τ'`)
  **plus S3's drift step** `clockDriftStep (v, τ) (mono, τ')`, keeping `Q τ' n mono`.
- **Interim clock specs**, S2's `time.Now.spec`/`time.Until.spec` shapes with the read's update:
  `time.Now.atomicSpec r Q` (`Spec/time/NowAtomic.lean`: pre `machineClockLb r ∗ readAU r Q`; post `Q τ' n mono ∗
  machineClockLb mono ∗ startNano ↦□ s ∗ ⌜t.hasMono → t.ext = mono − s⌝`), `time.Until.atomicSpec r t Q`
  (`d = subMonoOf t.ext (nanoOf mono − s)`).
- **The drift law** `Clock.readingDrift.law`: any two readings of a boot are within the drift bound
  (`clockPairOk`). **Does not fit S2's shape alone**: S2 gives a read only the previous reading, and S3's step
  is between consecutive readings; the lease's anchor and its expiry check are not consecutive and it does not
  see the readings between, so it cannot chain steps. It takes the pairwise law (S3's `DriftOk` is pairwise),
  passed as a law (`Remaining`'s `hDrift`), so the swap is a Link change.
- **The lease**: `leaseMeta`'s expiry conjunct gains an anchor, `∃ e oa, expiry ↦½ e ∗ leaseAnchor oa`
  (`oa : Option Clock.ClockAnchor`; `leaseAnchor (some a)` = `machineReadingAt a.n (a.mono, a.τ) ∗
  machineClockLb a.mono ∗ startNano ↦□ a.s`), with `leaseMetaAt … e oa`, `leaseMeta_at`, `anchorBound`,
  `leaseAnchor_bound`. `realExpiry e (some a)` (`LeaseRealTime.lean`) is `E = a.τ + (e.ext + a.s −
  a.mono)/(1+ρ)` when `e` has a monotonic reading and `a.s ≥ 0`, `a.mono > 0` (Go's; no `int64` wrap), else
  `none`. `refresh.spec` takes `readAU clockMinReading Q` and returns the anchor (`leaseAnchor (some a) ∗ Q a.τ
  a.n a.mono`); `Grant`, `Renew`, `Promote` store it (`forever`, `NewLessor`, `Recover`: `none`).
  `Remaining.spec` takes an optional lent share of `l.expiry` and an anchor and returns `remainingOf e oa d`;
  its proof reads `Until` at the anchor's bound and uses the drift law between the anchor and the read.
  **`Lease.expired` is a theorem** (was an axiom): `b = true` gives `realTimeLb τn` with `realExpiry e oa ≤ τn`,
  and still `¬ leasesNoExpiry`. `time.Time.IsZero.spec` now gives its result (`Remaining` needs a non-zero
  expiry for `leasesNoExpiryUntil`). Ledger: four entries of 2026-12-06.

### Interim and trust-boundary axioms (exact list)

- `time.Now.interim_atomic_wp_proof : time.Now.atomicSpec` (`Proof/time/NowAtomicInterim.lean`): S2 gives all
  but the drift step in `readAU`, which S3 gives;
- `time.Until.interim_atomic_wp_proof : time.Until.atomicSpec` (`Proof/time/UntilAtomicInterim.lean`; the same,
  and no `synctest` bubble);
- `Clock.interim_readingDrift_law : Clock.readingDrift.law` (`Proof/time/ClockDriftInterim.lean`): S3's pairwise
  `DriftOk`, transferred onto S2's readings with S2's real times as S3's labelling;
- trusted opaques `Clock.interim_realTimeName`, `Clock.interim_machineClockName`, `Clock.interim_machineHistName`
  (the ghost names S2's state interpretation allocates);
- `lease.leasesNoExpiryUntil.wp_proof` (`Proof/.../lease/LeasesNoExpiryUntil.lean`): not interim to S2, the
  remainder of the old `Lease.expired` axiom. **Deviation from the brief**: the old payload `b = true → ¬
  leasesNoExpiry` cannot be derived from the clock (the premise is an opaque statement about the real
  clock in top-level statements, and a law over ghost state would be forgeable, making the premise
  refutable), so it stays trusted, narrowed to what it says: under `leasesNoExpiry`, `time.Until` of a
  non-zero `Lease.expiry` value is positive. `Remaining`'s proof case-splits on the premise.

### Not done in stage A, and why

- `refresh`'s expiry is not yet related to `a.mono − a.s + extend + TTL`: that needs `Time.Add`'s monotonic reading
  (`t'.hasMono → t.hasMono ∧ t'.ext = t.ext + d`), provable over Perennial's translation (bit reasoning on
  `wall`'s nanoseconds; Perennial's `Time.Add.spec` says "some value"). Stage B.
- Go drops the monotonic reading of an expiry more than ~131 years ahead (`addSec`: the wall seconds field,
  33 bits from 1885) or on overflow; `realExpiry` is then `none` (no bound). Leases granted with
  `MaxLeaseTTL` (`authlease`, `leasecatchup`) are such: their expiry runs on the wall clock. No promise can be
  made for them (stage B), which is right: a wall-clock jump expires them early.

### Stage B's plan (extension of the per-lease ghost)

1. A lessor ghost map `id ↦ (e, a, E, promises)` whose authority is in `lessorMu` beside `leaseMeta`: `leaseMeta`'s
   free `oa` becomes the map's (agreement), so `E` is the lessor's, and `realExpiry e (some a) = some E`.
2. `Time.Add`'s monotonic spec (proved) → `refresh`'s post `e'.ext = a.mono − a.s + extend + TTL·10⁹`, so
   `E = a.τ + (extend + TTL)/(1+ρ)`.
3. Promises `leaseValidUntil id X` (persistent, minted in `refresh`'s `readAU` at grant and at renewal's
   acknowledgement, `X ≤ E`); `Promote(D)`'s refresh at its read: the promotion record `(claim, τ_p)`.
4. The expiry loop: `findExpiredLeases` carries `expired`'s `realTimeLb τn ≥ E` on `expiredC` (the revoke
   request), the apply retires the promises (`X ≤ E ≤ τn ≤ now`).
5. `leasesNoExpiry` restated over real time (or kept) once the server's lease path consumes the promises.
   **Owed with auth on when it is lifted** (#90 review 7503765041, ledger 2026-12-08 "the clients' KV-half invariant
   renamed"): the auth-on grant permit (`leaseGrantPermitM true`, `reqPropOkOn`'s grant form) gains the deposit
   (`grantDepOwn`), authlease's client-facing grant specs gain the client's deposit (`kvRevokeDep`), and `kvInvOn`
   gains `kvDepInv`, as with auth off. Also owed here: `promiseClaim.law` (a promise of L under claim c' is made only
   by the lessor primary under c' with L live; ledger 2026-12-08 "the expiry evidence is made in two halves", (a)),
   an invariant of the promises' authority, and the promotion record that bounds a previous primary's late
   acknowledgements by `Promote`'s extension.
6. The swap to S2 (a Link change): `RealTime.lean`'s ghost definitions give way to S2's (same names), the
   three interim axioms to S2's `time.Now.spec`/`time.Until.spec` lifted to atomic reads (S2's `wp_clockNowAU`)
   plus S3's transferred step and pairwise drift; `subMonoOf`/`nanoOf`/`clockMinReading` to S2's.

## 12. The S2 swap (2026-12-06): the clock reads proved from S2, the drift law the one interim assumption

S2 is the pin (merge of `lease-clock-pin/2026-12-06`, Perennial `lease-clock/2026-12-06` @ 195c7a6bd). Stage A's
interim vocabulary and two of its three interim axioms go.

### What was replaced

- **The ghost vocabulary.** `GooseLang/Ext/Clock/RealTime.lean` no longer defines ghost state: `ownRealTime`,
  `realTimeLb`, `machineClockLb`, `machineReadingAt`, their laws, `clockMinReading`, `Rat.posCountable` are S2's
  (`Perennial/GooseLang/Ext/Clock/Specs.lean`), `subMonoOf`/`nanoOf` S2's `time.subMonoOf`/`time.nanoOf`. The
  trusted opaques `Clock.interim_realTimeName`, `interim_machineClockName`, `interim_machineHistName` are gone. The
  module keeps the pure drift vocabulary (`rho`, `driftOk`, `clockDriftStep`, `clockPairOk`, `reachBound`, the
  `int64` lemmas, new `driftOk_of_pair`), `ClockAnchor`, `readAU` (unchanged: S2's update plus S3's step) and
  `readingDrift.law`, now over S2's names with `[HasExt clockExt]`.
- **`time.Now.interim_atomic_wp_proof`, `time.Until.interim_atomic_wp_proof`** (axioms) → theorems, linked in
  `Proof/time/ClockAtomicLinked.lean` (`time.Now.wp_atomic`, `time.Until.wp_atomic`, the `=` callees of the server's
  and mvccfull's Links). S2 has no atomic form of `now`/`runtimeNow`/`runtimeNano`/`Now`/`Until` (only
  `wp_clockNowAU` at the extension call), so each gets one here, proved as S2 proves the plain one
  (`Spec/time/{now_Atomic,runtimeNowAtomic,runtimeNanoAtomic}.lean` and their proofs; `NowAtomic`, `UntilAtomic`):
  the caller's update is passed down to the one clock read of each path. `time.now.atomic_wp_proof` meets S2's
  `wp_clockNowAU`: S2 gives the previous reading `(v, τ)` with `v ≤ mono`, `τ ≤ τ'`; `readAU`'s S3 step
  `clockDriftStep (v, τ) (mono, τ')` comes from the drift law (`hDrift` on readings `n − 1` and `n`, then
  `driftOk_of_pair`). So the step needs no assumption of its own: it is folded into the one law.
- **The lease.** `leaseAnchor (some a)` is `∃ _ : HasExt clockExt, anchorAt a` (`anchorAt a`: S2's
  `machineReadingAt a.n (a.mono, a.τ) ∗ machineClockLb a.mono ∗ startNano ↦□ a.s`, as before). S2's predicates
  need the instance; held inside the anchor it does not propagate to `leaseMeta` and the hundreds of definitions
  and specs that reach it. With the instance, `leaseAnchor_some_elim`/`_intro` give the same facts (the instance is
  a proposition). `remainingOf`, and the specs of `refresh`, `Remaining`, `expired`, take `[HasExt clockExt]`;
  the proofs that use them (`refresh`, `Remaining`, `expired`, `Less`, `Grant`, `Renew`, `Promote`,
  `findExpiredLeases`) have it as a section variable, and the Links' results get the binder (`etc/link_exts.py`).
  Ledger 2026-12-06 ("the clock specs ... move onto S2's").

### What remains interim

- **`Clock.interim_readingDrift_law : Clock.readingDrift.law`** (`Proof/time/ClockDriftInterim.lean`): the
  pairwise drift bound between any two `machineReadingAt` readings of one boot. S2 carries no drift bound, by
  design; S3's transfer discharges it, proving it inside S2's state interpretation (which holds each boot's
  readings) from the step condition over the per-boot history, `driftOk_iff_step`
  (`GooseLang/Ext/Clock/DriftLemmas.lean`) at its core (#90 7465041541). Users: `Remaining` (anchor against expiry
  check) and `time.now.atomic_wp_proof` (the step `readAU` gives). Caveat for its review: as a law quantified over
  every `HeapGS`, it states of any ghost names what S3 will give only of S2's state interpretation; S3's form (a
  fact obtained inside the interpretation, at a read) removes that.
- `lease.leasesNoExpiryUntil.wp_proof` is unchanged (not a clock axiom: §11).

### Build and trust

See STATUS.md's entry of this date for the build and the gates. `etc/tcb-baseline.txt` and the collection's
baseline are updated by `etc/tcb-report.py --check --update` only on a full build.

## §13. Near-miss: the interim drift law was an inconsistent axiom (2026-12-07)

`Clock.interim_readingDrift_law` (stage A, kept through the S2 swap) stated the pairwise drift bound as a
ghost-only entailment, `machineReadingAt i r ∗ machineReadingAt j r' ∗ ⌜i < j⌝ ⊢ drift bound`, quantified over
every `HeapGS`. Nothing ties those ghost readings to the execution in such a statement: a proof may construct a
`HeapGS` around ghost state holding any history, including one that violates the bound, and so (very likely)
derive `False`. Found by S3's writer while trying to prove it by a transfer (#90 7468003714); not demonstrated
in Lean. It never landed: it was on `lease-timing/2026-12-06` and the branches built on it, and reached the
lease's `Remaining`, `Lease.expired` (through `Remaining`'s anchor) and `time.now.atomic_wp_proof`.

What changed: the axiom is a `sorry` (`Proof/time/ClockDriftInterim.lean`), so everything resting on it is
visibly unfinished and cannot land (coordinator-E, #90 7468021634). The bound will come from the clock read's
atomic update instead, a fact of the read's step, over S2's restricted-semantics clock specs with the boot's
whole history in the state (the Perennial change assigned to S2's agent on `lease-clock`), with the drift
assumption carried by the transfer as for the file system.

The lesson, for interim axioms generally: **an interim axiom must be a spec of a program step (a Hoare triple
or an atomic update at a call), never a bare entailment about ghost state.** A ghost-only law is true only of
the ghost state the real invariants maintain, and quantified over every `HeapGS` it asserts it of every ghost
state a proof can build. Before writing one, ask what stops a proof from allocating ghost state that violates it.

## §14. S2's minimal state (2026-12-07): the clock users moved; the drift law still needs Perennial

Branch `lease-s3rev/2026-12-07`, merging `lease-clock-pin/2026-12-06` (Perennial `lease-clock/2026-12-06` @
5519c6f70: real time `Nat` ns, a machine keeps only its boot's last reading, `machineReadingAt` gone).

- **Moved** (ledger 2026-12-07): `readAU r Q` is S2's update passed through (`prev`, `⌜∀ R, ClockStepSat R → R prev
  (mono, τ')⌝`), `Q : Nat → w64 → IProp`; `ClockAnchor` is `(mono, τ : Nat, s)` and `anchorAt a` is
  `machineClockLb a.mono ∗ realTimeLb a.τ ∗ startNano ↦□ a.s`; real times `Nat` (`realExpiry` stays in ℚ).
  `time.now.atomic_wp_proof` takes no drift law any more: its update is S2's.
- **S3's text** revised (`notes/lease-timing-s3-packet.md`, "Delta 2026-12-07"): `driftOk` over `w64 × Nat`,
  `ReadingOk` over `last`, the reading clause `0 < mono < 2^62`, wall clock in Go's window and before 2125
  (`wallLimitSec`). `Drift.lean`/`DriftLemmas.lean` (the trace form) deleted.
- **Not done: the drift law's `sorry`** (`Clock.interim_readingDrift_law`, now over the interim token
  `Clock.bootReading x = machineClockLb x.1 ∗ realTimeLb x.2`, false as stated; its only user is `Remaining`, and
  `Lease.expired` through it). The planned route (a per-boot history kept by the lease proof, appended in
  `wp_clockNowAU`'s update) is unsound: `prev` and the step's `R` reach only the caller of that read, and most of
  the server machine's readings are plain `time.Now`s outside the lease (zap, rafthttp, v2stats, `rate`,
  `OpenBackend`, the lessor's own `scheduleCheckpointIfNeeded`), so such a history misses readings and the
  steps between the anchor and the expiry check cannot be chained. The history has to be in the clock's state
  interpretation, with the chain of `R`s: a Perennial change (`notes/perennial-changes.md`, "The clock: a
  reading's drift bound", update of 2026-12-07). Once it lands: `readAU`'s update gains the history fragments and
  the chain fact, `bootReading` becomes the history fragment, `Remaining` uses `histOk_pair`, the law goes, and the
  proofs run over `clockSemStall` (S3's step as `R`); the wall-clock clause of S3 is not an `R` (it is about the
  result's seconds), so the transfer needs a second restriction or a wider `R`.

## §15. S2's history (2026-12-07): the drift bound proved; no clock interim assumption left

Branch `lease-s3rev/2026-12-07`, pinning Perennial `clock-hist/2026-12-07` @ 8386854bd (S2's follow-up to §14): the
boot's readings are in the clock's state interpretation (`machineHist l`, persistent, any two prefix-ordered), with
the chain of every restriction the semantics satisfies (`clockChain R machineBootPrev l`), and the restrictions `R`
see the whole reading `(sec, nsec, mono, real)`.

- **S3** (`EnvAssumption.lean`): `ReadingOk` is one condition on the whole reading, `ReadingCond prev (sec, nsec,
  mono, real)` (the drift against `prev`, `0 < mono < 2^62`, the wall clock in Go's window and before 2125), spelled
  as S2's `ClockReadingOk ReadingCond` (`readingOk_iff`): the wall clause is carried by the same restriction.
  Packet: `notes/lease-timing-s3-packet.md`, "Delta 2026-12-07".
- **The drift bound** (`GooseLang/Ext/Clock/ReadingDrift.lean`, proved): `bootReading x` is now one of the boot's
  readings in S2's history (`∃ l, machineHist l ∗ ⌜last l = x⌝ ∗ ⌜∀ R, ClockStepSat R → clockChain R _ l⌝`), and
  `readingDrift x y : bootReading x ∗ bootReading y ⊢ ⌜ClockStepSat ReadingCond → clockPairOk x y⌝`: the longer
  history holds both readings, S3's condition along it is the step form (`histOk_of_chain`), and the steps add up
  (`histOk_clockPairOk`). `Clock.interim_readingDrift_law` and `Proof/time/ClockDriftInterim.lean` are deleted.
- **The lease**: `readAU` passes S2's whole update through (`hist`, `machineHist (hist ++ [new])`, the chain);
  `readAU_reading` keeps the reading as a `bootReading`; `anchorAt a` gains `bootReading (a.mono, a.τ)` (`refresh`
  records it); `Remaining` gets its reading's `bootReading` and applies `readingDrift` against the anchor's.
  `Remaining.wp_proof` takes no drift law. Ledger 2026-12-07 ("the drift law's token ...").
- **The restriction is an implication in the posts.** `remainingOf`'s and `Lease.expired`'s real-time bound now
  reads `ClockStepSat Clock.ReadingCond → ∀ E, realExpiry e oa = some E → E ≤ τn`: the bound holds where the clock's
  semantics satisfies S3's condition. The Links instantiate the clock's semantics at `clock_semantics` (every
  `[HasExt clockExt]` resolves its `ExtSemantics clockExt` to it), which does not satisfy it, so today the
  implication is vacuous. It gains content when the lease's proofs run over `clockSemStall ReadingCond` (S3's
  transfer: a run of `clock_semantics` under `Clock.EnvAssumption` is one of `clockSemStall ReadingCond`, because
  `ReadingOk` is `ClockReadingOk ReadingCond`, `clockSemStall_of_real`), which needs the specs and Links that reach
  the lease generic in the clock's semantics (`[S : ExtSemantics clockExt] [ClockSemOk]` before `[HasExt
  clockExt]`) and the lease anchor's `∃ _ : HasExt clockExt` to carry the semantics. Not done here.
- **Interim axioms of `time`**: none left. `time.Now`/`time.Until`'s `interim_atomic_wp_proof` were retired in the S2
  swap (§12); their stale lines in `etc/tcb-baseline.txt` (and the three `Clock.interim_*Name` opaques') are removed.
- **For `renew`'s helpers** (on `lease-scw-proof`): `Clock.machineHist_drift` (the pairwise bound from two
  `machineHist` fragments and their `clockChain ReadingCond` facts), `Clock.readingDrift` (from two
  `bootReading`s), `Clock.readingCond_mono`/`read_mono_pos` (a reading S3 allows has `0 < mono < 2^62`), all in
  `GooseLang/Ext/Clock/ReadingDrift.lean`.
- **`lease.leasesNoExpiryUntil.wp_proof` stays an axiom.** It says that under the deployment premise
  `leasesNoExpiry` (no lease expires while the program runs) `time.Until` of a lease's expiry is positive. The drift
  bound relates two readings of a boot; it says nothing of when the clients renew, which is what keeps a lease's
  `Until` positive. Retiring it needs S5's renewal argument (stage B), not the clock.

## §16. lease-fix5: the revoke goroutine's expiry reading under the lessor's lock (2026-12-08)

The pin moved to `lease-fix5/2026-12-08` (`a854f53`). Since lease-fix2 to lease-fix4,
`revokeExpiredLease` read `Remaining()` without the lessor's lock, between `Renew`'s locked check
and its refresh. It now asks `Lessor.Expired(id)`, under the lock. Step (ii) of the design rests on
that locked reading.

`notes/lease-fix5-race.md` has:
- the race, its test (out of the verified code), and the fix;
- the Lean side: `Expired`'s spec, and the open level question that the two `sorry`s mark.

## §17. lease-fix6: a snapshot's claim loaded before the lessor recovers from it (2026-12-08)

The pin moved again, to `lease-fix6/2026-12-08` (`ba17ead`, on lease-fix5). `applySnapshot` now runs
`loadLeaseClaim(newbe)` before `lessor.Recover`. Until then a lessor could stay primary under a
superseded claim, with the recovered leases `forever`, and renew one.
`notes/lease-fix6-restore-race.md` has the race, its test and the fix; next to it is
`notes/lease-fix5-race.md` (§16).

## §18. lease-fix7: every snapshot restore demotes the lessor (2026-12-08)

The pin moved again, to `lease-fix7/2026-12-08` (`a78cf07`, on lease-fix6). `applySnapshot` now runs
`leaseDemote()`, then `loadLeaseClaim(newbe)`, then `lessor.Recover`. Until then a restore under the member's
own claim revived, `forever`, a lease whose revocation tagged with that claim was still pending.
`notes/lease-fix7-restore-own-claim.md` has the race, the test and the fix, and why the demotion composes; it
also has `Promote`'s pile-up bound (no bug). Next to it: `notes/lease-fix5-race.md` (§16) and
`notes/lease-fix6-restore-race.md` (§17).


## §19. lease-fix8: a claim of this member's is committed before it promotes (2026-12-08)

The pin moved to `lease-fix8/2026-12-08` (`9761295`, on lease-fix7). `ApplyLeasePrimary` runs
`s.Backend().ForceCommit()` before `s.leasePromote(number)` when the claim names this member. Until then a restart
that replayed the member's own claim, whose backend commit a crash had lost, promoted it again under the same number,
reviving a lease whose revocation tagged with that number was pending. `notes/lease-fix8-replay-promote.md` has the
race, the test and the fix, and why a claim now promotes a member at most once across boots. Next to it:
`notes/lease-fix5-race.md` (§16), `notes/lease-fix6-restore-race.md` (§17) and
`notes/lease-fix7-restore-own-claim.md` (§18).

## §20. lease-fix9: `Renew` refuses a renewal across a demotion (2026-12-08)

The pin moved to `lease-fix9/2026-12-08` (`84bbc6b`, on lease-fix8), which the verification pins (`etc/goose.py`,
project etcd). `Renew`'s second section returns `ErrNotPrimary` when `le.demotec` is no longer the channel its first
section captured. Until then a `Demote` between the two sections let the renewal refresh a `forever` lease to
now+TTL, dropping `Promote`'s extension, so a stale revoke goroutine revoked it under the still-latest claim before
the previous primary's promise. `notes/lease-fix9-demote-renew.md` has the race, the test, the fix and the sweep of
the other two-section paths.

**The per-writer table is the closure argument.** Five fork races (fix5 to fix9) were found by the per-writer table
(the ledger's item 1 entry), each row a writer of a lease's expiry or of the claim. With fix9 every row holds, and
that table is now the argument that the fork's lease code keeps the invariant. Any later change to
`lease_primary.go` or `lessor.go` re-runs the table, row by row, before the pin moves.
