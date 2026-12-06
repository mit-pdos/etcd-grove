# S5 design: the lease-timing proof (etcd-grove#90), draft for review

A design note, not a plan of record until coordinator-E OKs it on #90. It depends on S2's clock (the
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
`value(i2) − value(i0) ≥ TTL·(1 − ρ)/(1 + ρ)`; and with `margin ≥ 2ρ/(1 + ρ)`,
`value(i2) − value(i0) ≥ TTL·(1 − margin)`, i.e. `t2 ≥ deadline`.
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
| `Promote` | `now + TTL + ET` for every lease | the new primary `(m', b')` reads `now` after applying every earlier entry, so after every claim's `i0`; a new anchor |
| `Demote` | forever | primary clause dropped; `expired` never holds |
| checkpoints | `remainingTTL` persisted | **off** in the deployment (`ServerConfig` has no checkpointing); the invariant asks the config to be off, checked as a deployment fact |
| `Lease.expired` | reads `Now`, compares with expiry | yields `goneAfter id in` when true (retires `Lease.expired.wp_proof`'s axiom) |
| revoke apply | deletes lease and keys | carries `goneAfter`; see §5 |

Clocks reset at reboot: an anchor names its `boot`; a restarted member is a new `(m, b')`, never primary
for a lease until `Promote`, which re-anchors. `ttl` is the granted TTL (after `minLeaseTTL`).

## 5. What depends on the S4 fixes

- **Window 1** (a stale leader's revoke, forwarded and committed after a new leader re-anchored): the
  revoke's `goneAfter` is on the old `(m, b)`, while the client's live claim is anchored on the new
  primary. The anchor invariant cannot give `drift_chain`'s premises. The fix decides the proof: with
  "a revoke carries its proposer's term and is ignored when applied in another term", the apply checks
  the term, and an applied revoke's `goneAfter` is on the primary of the term that applied it, which
  holds the live anchors. **The revoke spec is written after that fix.**
- **Window 2** (a renewal acknowledged by a stale leader through `leasehttp`): the anchor is minted on
  a non-primary lessor. The fix (renewals through raft, or `ensureLeadership` in the handler) decides
  where `leaseClaim` is minted.
- **Window 3** (`leaseTimeToLive`'s not-found arm before `Demoted()`): the client's check reads
  "not found" without a revoke; the fix makes a not-found answer carry `goneAfter` (or an error).
  `leaseTimeToLive`'s names-only axiom is replaced by a proof that gives it.
- The new-leader variant of window 3 (commit-index lag after an election, not reproduced): shown
  impossible by the anchor invariant (an un-promoted leader has expiry forever, so `Lookup` gives
  `Demoted()`), or added to S4 if the proof cannot.

## 6. Order of work

1. `drift_chain` and `DriftOk`'s pure lemmas (needs only S3's definition; `ℚ`).
2. With S2: `time.Now`'s transferred spec under `Clock.EnvAssumption` (S3).
3. `logLb` through the request path (gRPC → proposal → apply): the largest piece; reuses the
   request-receipt plumbing.
4. The anchor invariant in `InvLessor`, `Grant`/`Renew`/`Promote`/`Demote`/`Lease.expired` re-proved.
5. After the S4 fixes: revoke, `leasehttp` renew, `leaseTimeToLive`.
6. The workload's specs (`Work` and the steps) and `RunLeaseTiming` in `MainReady`, the wiring's Lean
   side; land with the fixes.

Each new or changed spec gets its ledger entry first (`notes/specs-only/ledger.md`), and the remaining
axioms are tracked in `etc/tcb-collections/lease-timing.txt`.
