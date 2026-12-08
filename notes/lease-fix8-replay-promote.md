# lease-fix8: a claim replayed after a crash promoted the lessor again under the same number (etcd-grove#90)

Found by review (#90, the fourth suspected race of the per-writer table). It is a bug in our fork's lease
fix, not in upstream etcd: the claims, their numbering and the claim-tagged revocation are ours. So it is
recorded here, not in `issues/`. The fix is in fork `upamanyus/etcd`, branch `lease-fix8/2026-12-08`
(`9761295`, on `lease-fix7/2026-12-08`, `a78cf07`). It holds the fix only. The test needs no hook, and it is
on two branches of its own:
- `lease-fix8-test/2026-12-08` (`a68fabf`): the test on top of the fix (passes);
- `lease-fix8-test-before/2026-12-08` (`d6754e1`): the same test on `lease-fix7`, without the fix (fails).

## The race (line numbers at `a78cf07`)

`ApplyLeasePrimary` (`server/etcdserver/lease_primary.go:79-92`) numbers a claim as the persisted count plus
one (`:82-83`) and promotes when the claim is this member's (`:87-88`). The count and the consistent index
reach the disk only at the backend's next batch commit. Nothing forced it. So a claim of P's could promote P,
and P's revoke loop could read it, while neither was on disk.

Each step holds:
1. **P promotes under c with nothing on disk.** P, a follower (it proposed c as leader and lost the
   leadership), applies c: `Promote` runs, `leaseClaimMine = c`. The backend's next commit, due within 100 ms
   (`storage/backend/backend.go:466-481`), stalls in fsync. It holds the batch lock (`batch_tx.go:362-366`)
   and `readTx`'s lock (`:374-379`) throughout.
2. **The revoke path does not wait for the backend.**
   - The server's run loop only schedules the apply job (`server.go:862-864`); it keeps receiving from
     `expiredLeaseC` (`:865-866`).
   - The lessor's `revokeExpiredLeases` (`lessor.go:671-694`) and `Expired` (`:488`) take `le.mu` only.
     `le.mu` is held across a backend write only by the lessor's apply-side calls (`Grant` `:317`, `Revoke`
     `:364`, `Checkpoint` `:380`). The apply job blocks on the batch lock only at its next backend write, and
     holds `le.mu` there only if that write is a lease grant, revoke or checkpoint.
   - `ensureLeadership` passes on an active member (`server.go:938-943`): the ticks come from the raft loop.
   - `revokeExpiredLease` (`lease_primary.go:338-352`) reads `leaseClaimMine`, an atomic.
     `processInternalRaftRequestOnce` (`v3_server.go:1062-1122`) reads the applied and committed indices
     (atomics; it refuses only past a 5000-entry gap). It reads the auth info and registers a wait, then calls
     `Propose`. None of these needs the batch lock or anything else the apply job holds.
3. **P's raft keeps forwarding.** The raft loop (`raft.go:178-366`) hands the batch to `applyc` and goes on.
   `applyc` is received by the run loop, which only schedules. `notifyc` has capacity 1 and is per batch
   (`:230`). The loop waits for the apply only for a conf change (`:329-337`). raft treats the entries as
   applied at `Advance` (`:359`). So the tick, heartbeats and a forwarded `MsgProp` (R, tagged c) all go out
   while the apply job is blocked.
4. **The crash, then the restart.** P crashes before the commit completes. On disk, the consistent index and
   the claim count are below c: both are saved in one bbolt transaction, the count by the apply and the index
   by the pre-commit hook (`storage/hooks.go:45`, `cindex.go:142-150`). At boot, `loadLeaseClaim`
   (`server.go:405`) does not promote: `leaseClaimMine` is 0 (`lease_primary.go:112`).
5. **The replay promotes P again under c.** raft replays the entries above the snapshot. Those above the
   persisted consistent index are applied with `ApplyBoth` (`server.go:1975-1980`), and
   `uber_applier.go:162-164` dispatches `ApplyLeasePrimary`. That reads the persisted count c−1 and numbers
   the claim c again. `leasePromote(c)` runs, and `Promote` gives L the expiry now'+D+TTL.
6. **A renewal under c is acknowledged.** `leasePrimaryLoop` (kicked by the promote) confirms c. A renewal of
   L is acknowledged under c, and its holder is promised X.
7. **R deletes L before X.** R commits after that confirmation's read, with no claim between c and R. The
   gate (`uber_applier.go:155`) finds c still the latest, and `Revoke` deletes L before X.

**What the window needs.** All three are environmental; none is excluded by the code:
- **A long stall.** P's bbolt fsync stalls for at least D+TTL: a failing or saturated disk.
- **No later claim.** No claim is appended between c and R. This is `lease-fix7`'s condition, but here it
  lasts seconds: the leader Q refuses its own claim with `ErrTooManyRequests` (its apply lags by more than
  5000 entries), or Q's `leaseClaimMine` is a stale claim of its own.
- **R commits late.** R stays uncommitted until P's first confirmation after the restart has read Q's commit
  index. Otherwise the replay applies R before the read returns, and the renewal finds L gone. Examples: Q's
  only other follower is in `StateSnapshot`, so it acknowledges heartbeats but not appends; or R reaches the
  quorum through P's own append after the restart, racing P's `ReadIndex`.

The window is narrow, but nothing in the code closes it.

## The test

The test is `TestLeaseClaimReplayAfterCrashDoesNotPromoteAgain`
(`server/etcdserver/lease_primary_replay_promote_test.go`). It has no hook.

How it models the crash:
- **The stall.** The member's backend has a one-hour batch interval, so it commits only when forced.
- **The crash.** It is the backend file as committed at that moment: an open bbolt file holds exactly its
  committed pages.

The member is booted like `TestLeaseClaimReplayIdempotent`'s `replayTestServer`: the real applier chain,
with entries going through `EtcdServer.apply`. As in `lease-fix7`'s test, it has a node recorder, and a wait
that answers proposals at once.

Boot 1:
- P (1) follows Q (2). It applies a grant of L (TTL 1 s) at index 1, which is committed (a periodic commit
  before the stall).
- It applies its claim 1 at index 2, which promotes it.
- L expires (D = 100 ms). `revokeExpiredLease` proposes R tagged 1.
- The test copies the backend file: the crash.

Boot 2, over the copy:
- raft replays both entries.
- If P is primary, the test stores a fresh confirmation of its claim: R is not committed yet.
- A renewal of L arrives. If it is acknowledged while R's claim is still the latest, the test fails.
  Otherwise it requires `ErrNotPrimary`.

On `lease-fix8-test-before` (`lease-fix7` plus the test) it fails, three runs out of three:

    lease_primary_replay_promote_test.go:214: lease 7 renewed and acknowledged (TTL 1s) under claim 1 after a
    restart that replayed the claim, while its revocation, proposed under the same, still latest, claim before
    the crash, is pending: the applier applies it (uber_applier.go's LeaseRevokeClaim check), deleting the
    lease before the renewal's promised expiry

On `lease-fix8-test` (`lease-fix8` plus the test) it passes, three runs out of three. `TestLeaseClaimReplayIdempotent`,
`TestLeasePrimaryNoDoublePromotion` and `TestLeaseClaimNumberIgnoresEmptyEntries` pass as well.

## The fix

`ApplyLeasePrimary` calls `s.Backend().ForceCommit()` just before `s.leasePromote(number)`, on the promote branch
only. That is the whole diff (one line, plus comments).

Two options were weighed:
- **(i) Commit before promoting (chosen).** The forced commit makes the claim and the consistent index (index ≥ c's
  entry) durable in one bbolt transaction before P is primary under c. Any later apply of c's entry, in this boot
  or a later one, is at or below the persisted consistent index. So it is `ApplyV2storeOnly`
  (`server.go:1975-1980`), and `uber_applier.go:130-132` returns before the `LeasePrimary` dispatch.
- **(ii) At boot, promote under a replayed claim only once it is committed.** This needs the boot path to tell
  replayed entries apart (the consistent index at boot), and a deferred promote. It is the same fsync, later, with
  more code.

**A crash during the forced commit.** bbolt's commit is atomic, and `leasePromote` runs only after `ForceCommit`
returns.
- If the commit did not reach the disk, nothing was promoted under c in that boot: no renewal was acknowledged and no
  revocation was read under c. The replay's promotion is then the first under c.
- If it did reach the disk, the replay does not promote, and neither does `loadLeaseClaim` (`lease_primary.go:112`
  only demotes). P is primary again only under a later claim of its own.

**A failed commit.** `batchTx.commit` calls `lg.Fatal` on a commit error (`batch_tx.go:300-301`): the process exits
before `leasePromote`, and the restart is the case above.

**A stalled commit.** This affects liveness only.
- The apply loop blocks in `ForceCommit`, perhaps past D+TTL. The periodic commit stalls it the same way at its next
  backend write.
- `leaseClaimLatest` is already c (`lease_primary.go:88`), and `leaseClaimMine` is not c. It is 0, or an older claim
  c0 < c of P's if P was still primary under c0.
- Under c0, `confirmLeaseClaim` fails (`LeaseClaimCurrent(c0)` is false, `:186`), so `waitLeaseAckWindow` stops
  acknowledging within δ of c0's last confirmation (`:224`). That is the normal argument: c commits after that
  confirmation's read, and c's `Promote`, delayed by the stall, extends every lease by D+TTL from a later time.
- Revocations P proposes under c0 meanwhile are skipped at apply (c is later).
- So nothing is acknowledged under c until c is durable, and nothing under c0 beyond δ after its last confirmation.

**Lock and hook order.**
- **Same commit path.** `ForceCommit` is `b.batchTx.Commit()` (`backend.go:380-382`), the call the periodic commit
  makes (`:478`). It takes the batch lock, then `readTx`'s lock (`batch_tx.go:362-366`, `:374-379`), and runs `OnPreCommitUnsafe`
  (`:381-386`): etcdserver's `BackendHooks` saves the consistent index (`cindex.UnsafeSave`), then the dirty
  confstate (`storage/hooks.go:45-54`). Then it commits bbolt. The order is the same as a periodic commit's, because
  it is the same code.
- **The consistent index saved.** It is c's index: `ApplyLeasePrimary`'s `LockInsideApply` ran
  `getTxPostLockInsideApplyHook`, which sets it from the applying index (`server.go:2514-2520`).
- **No deadlock.** When `ApplyLeasePrimary` reaches `ForceCommit`, the apply goroutine holds no backend lock:
  `ApplyLeasePrimary` released the batch lock (`tx.Unlock()`, `lease_primary.go:85`), `Backend()` releases `bemu`
  before returning (`server.go:2453-2457`), and the applier chain above it holds only `authApplierV3.mu`
  (`apply/auth.go:44`). The commit path never takes `aa.mu`, `leasePrimaryMu` or `le.mu`; the pre-commit hook takes
  only `ci.pairMu` and `confStateLock`, which the apply goroutine does not hold here.
- **Precedent.** etcd already forces commits on the apply side (the physical compaction,
  `v3_server.go:413`).

**The cost.** One fsync per `LeasePrimary` entry naming this member, on that member only. Other members' claims do not
force a commit. Claims are made by a leader that is not primary, every δ/2 until one applies. That is a few per
election.

Tests on `lease-fix8` (the whole packages, without the test):
- `server/lease/...`: pass;
- `server/etcdserver`, the whole package: pass;
- `server/etcdserver/apply -run Lease`: pass;
- `etcdutl`: builds and vets;
- `gofmt`: clean.

## For the Lean side: one promotion per claim

After the fix, a claim promotes this member at most once across all boots. So the ghost's tag can stay c; it needs no
`(boot, c)`.

- **Durable before the promotion.** A promotion under c happens only in `ApplyLeasePrimary`, for an entry applied with
  `ApplyBoth` (`server.go:1975-1980`, `uber_applier.go:130-132`). It happens after `ForceCommit` has made the count c
  and a consistent index of at least c's entry index durable, in one transaction.
- **The persisted consistent index never decreases.**
  - The hook saves it only upward (`server.go:2517`).
  - `applySnapshot` installs only a snapshot above the applied index, and that snapshot's index is at most its
    database's consistent index (`verifyConsistentIndexIsLatest`, `server.go:1241-1249`).
  - At boot, the snapshot's database is opened only when the backend's index is below the snapshot's.
- **No second dispatch.** Every later apply of c's entry is therefore at or below the persisted consistent index, and
  is not dispatched to `ApplyLeasePrimary`.
- **No other entry gets c.** Every entry applied after it is numbered from a persisted count of at least c.
- **The other promotion paths.** `loadLeaseClaim` never promotes, and `applySnapshot` demotes (`lease-fix7`).

This rests on fsync being honoured. `--unsafe-no-fsync` (`backend.go:230`) voids it, as it voids the consistent
index's own guarantee.

**A premise of the Go code, not of the proof: the member never sets `UnsafeNoFsync`.** The member program builds its
`config.ServerConfig` as one literal (`examples/etcd/dist/server/server.go:111-134`) that omits the field, so it is
`false`: a fact of the code, cited as `lessorExtra`'s `cp = nil` is (`notes/lease-timing-s5.md`, "checkpoints").

**Pending.** coordinator-E's approval of this fix (#90 7505970979) is conditional on etcd-grove-03 confirming that the
forced commit fits the owned-`Hk` model (#84 7505997773); not yet confirmed.

**The proof (2026-12-08, pin at `lease-fix9` `84bbc6b`).** `ApplyLeasePrimary`'s own-claim branch is a marked `sorry`:
`backend.ForceCommit.spec` takes the backend's write token (`wbTok γ`) with `isBackend`, `bOpen` and a
`commitReqD`, and the write token `ApplyLeasePrimary.spec` gives (`apply.bkWT d`) is consumed by `tx.Unlock()` before
the forced commit. The spec change it needs, not made (it waits for approval): before, the precondition holds one
`apply.bkWT d`; after, two (`apply.bkWT d ∗ apply.bkWT d`, the second for `ForceCommit`, given back in the post or
consumed), with the same in `apply.lpOk`'s `ApplyLeasePrimary` triple (`apply/InvUber.lean`), which reaches the uber
applier's dispatcher. `isBackend` comes from `srvBeRO d`, `bOpen` lent from `bkRT`'s, `commitReqD` at `X = True` by
its left disjunct. The demote branch is proved.

## Upstream

Upstream etcd (`/home/ubuntu/etcd`, `ea8b59433`) has no claims, so no claim numbers and no claim-tagged revocations.
Its lessor is promoted when a leader applies an empty entry (`server/etcdserver/server.go:1957-1961`, guarded by
`isLeader()`). A replay at boot runs as a follower and does not promote. The stale-leader windows it has are the known
etcd-io/etcd#15247. Nothing to record in `issues/`.
