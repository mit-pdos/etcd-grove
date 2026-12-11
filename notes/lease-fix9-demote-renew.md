# lease-fix9: a Demote between Renew's two sections dropped Promote's extension (etcd-grove#90)

Found by review (#90, the fifth suspected race of the per-writer table; review 7505116616's point 2
gave the Demote interleaving, which there only broke the ghost). It is a bug in our fork's lease fix,
not in upstream etcd: `refreshKeepLater`, the claims and the claim-tagged revocation are ours. So it is
recorded here, not in `issues/`. The fix is in fork `upamanyus/etcd`, branch `lease-fix9/2026-12-08`
(`84bbc6b`, on `lease-fix8/2026-12-08`, `9761295`). It holds the fix only. The test needs two pause
hooks, kept out of the verified code as in `lease-fix5`, on two branches of their own:
- `lease-fix9-test/2026-12-08` (`8cdb0c0`): the hooks and the test on top of the fix (passes);
- `lease-fix9-test-before/2026-12-08` (`837f881`): the same hooks and test on `lease-fix8`, without the
  fix (fails).

## The race (line numbers at `9761295`)

`Renew` (`server/lease/lessor.go:401`) has two critical sections. The first (`:402-419`) checks
`isPrimary()`, captures `demotec` and finds the lease. The second (`:447-476`) re-reads the lease, checks
`expired()` and calls `refreshKeepLater()`. It did not re-check primacy. `Demote` (`:565-581`) sets every
expiry to `forever`, the zero time. `refreshKeepLater` (`lease.go:98-105`) replaces a zero expiry with
now+TTL, which is earlier than the s+D+TTL that `Promote` (`lessor.go:519`) set.

Each step holds:
1. **P promotes under c.** P_old is primary under c_old and confirms it at reading a. P's claim c commits
   after a. P applies it at s. Before that P was demoted (c_old named another member), so L was `forever`;
   `Promote`'s `refresh(extend)` sets the expiry unconditionally, `forever` or not: L gets s+D+TTL. Then
   `leaseClaimMine = c` (`lease_primary.go:131-132`).
2. **G reads c.** G is a per-lease goroutine of the server's `revokeExpiredLeases` (`server.go:878-931`).
   It reads `leaseClaimMine` when it runs (`lease_primary.go:350`), not when it is spawned. Between s and
   the Demote, L's expiry is s+D+TTL, so the lessor does not send L then. G comes from a list the lessor
   sent earlier, while P was primary under an earlier claim c0 of its own: the list waits up to 16 deep in
   `expiredC` (`lessor.go:242`), the outer goroutine in `ensureLeadership`'s linearizable read (up to
   `ReqTimeout`, `server.go:887`), and G itself in the `maxPendingRevokes` slots (`:895-899`). So G,
   spawned before `Promote(c)`, reads c. It then pauses between `:350` and `:354`.
3. **B passes the first section.** `leaseRenewAsPrimary` reads c (`:256`); `Renew` passes `isPrimary()`
   and finds L live (`lessor.go:402-420`). B pauses before `:447`: a preemption, or, with checkpointing
   on, the `le.cp` raft request between the sections (`:441-445`).
4. **P is demoted.** P loses leadership: `updateLeadership` (`server.go:787-791`) runs `leaseDemote`
   (`leaseClaimMine = 0`, then `Demote`: L `forever`). A follower P also runs it on any leader change
   (`raft.go:194-213`: `updateLeadership` runs on every `SoftState`, and `isLeader()` is false). Or
   `applySnapshot`'s demote (`server.go:1124`), after which `Recover` installs a `forever` L. No claim is
   applied, so c is still the latest.
5. **B refreshes L to τ_B+TTL.** The second section checks neither primacy nor `demotec`. L is `forever`,
   so not expired, and `refreshKeepLater` sets τ_B+TTL. B is not acknowledged (`waitLeaseAckWindow` sees
   `leaseClaimMine = 0`, `:228`).
6. **P_old acknowledges under c_old.** P_old has not applied c. It acknowledges a renewal of L within δ
   of a, at τ0 > τ_B (P's steps 1-5 all fit inside δ). Its holder is promised X = τ0+TTL. This is outside
   P's view: P_old's acknowledgement depends only on its own confirmation at a and its own
   `leaseClaimMine`, so the test models it as the promise X = τ0+TTL with τ0 just before a+δ.
7. **G revokes before X.** G resumes at t_r in (τ_B+TTL, X). `Expired(L)` (`lessor.go:488`) is true; it
   does not look at primacy. G proposes R tagged c.
8. **R applies.** With no claim between c and R, `uber_applier.go:155` finds c still the latest, and
   `Revoke` deletes L before X.

**What the window needs.**
- **A pause of at least TTL** (min 2 s at the default election timeout) between two adjacent lines of G
  (`:350`-`:354`): scheduler starvation of one goroutine. The verification treats the schedule as
  adversarial, so it is a counterexample there regardless.
- **B across the Demote.** A preemption between the sections, or a checkpoint's raft round trip.
- **The demote within δ of a** (δ ≈ 818 ms at the default D = 1 s, ρ = 10%): P loses leadership, sees a
  leader change, or installs a snapshot just after promoting.
- **No later claim for about TTL.** `lease-fix7`'s condition: the new leader's claim is refused
  (`ErrTooManyRequests`) or not proposed (a stale `leaseClaimMine` of its own).

## The test

The test is `TestLeaseDemoteBetweenRenewSectionsKeepsPromoteExtension`
(`server/etcdserver/lease_primary_demote_renew_test.go`). The member is set up as `lease-fix5`'s test
does (a node recorder and a pre-filled wait), with D = 500 ms and TTL 1 s. It needs two hooks, nil in
production, on the test branches only:
- `lease.RenewBetweenSectionsTestHook`, in `Renew` just before the second section's `le.mu.Lock()`;
- `leaseRevokeAfterClaimReadTestHook` (etcdserver), in `revokeExpiredLease` between the claim read and
  `Expired`.

No hook-free version exists: G's two reads are adjacent lines, and a writer holding `le.mu` cannot stall
G past a Demote (Go's `RWMutex` lets the waiting reader in before the waiting writer).

The steps:
- Claim 1 names member 2 (P_old); L is granted (`forever` on P).
- a = now; P's claim 2 applies and promotes P.
- G runs `revokeExpiredLease(L)`, reads claim 2 and pauses.
- B runs `leaseRenewAsPrimary(L)` and pauses between the sections.
- `leaseDemote()`; B resumes and must get `ErrNotPrimary`.
- τ0 = a+δ−1 ms (the test requires the steps above to finish before it); X = τ0+TTL.
- G resumes at X−200 ms.
- If a revocation of L tagged with the still-latest claim was proposed before X, the test fails.

Why this assertion and not "L's expiry on P never drops below s+D+TTL": the expiry of a demoted lessor
is read only by `Expired`, so the drop alone revokes nothing. The client-visible failure is the
revocation, tagged with a claim the applier accepts, proposed before a promise the previous primary
gave. The expiry drop is the cause; the fix restores that invariant too.

On `lease-fix9-test-before` (`lease-fix8` plus the test) it fails, three runs out of three:

    lease_primary_demote_renew_test.go:133: lease 7 revoked under claim 2, still the latest claim,
    198.372374ms before the expiry X that P_old's renewal under claim 1 promised (acknowledged within δ of
    its confirmation, which precedes claim 2's commit): a Demote between Renew's two sections let the
    renewal refresh L from forever to now+TTL, dropping Promote's extension; the applier applies the
    revocation (uber_applier.go's LeaseRevokeClaim check), deleting L before X

On `lease-fix9-test` (`lease-fix9` plus the test) it passes, three runs out of three.

## The fix

`Renew`'s second section returns `ErrNotPrimary` unless `le.demotec` is still the channel the first section
captured. That is the whole diff (three lines, plus comments; `refreshKeepLater`'s comment updated).

Three options were weighed:
- **(i) Re-check `demotec` at `:447` (chosen).** `Promote` and `Demote` both replace `demotec` under `le.mu`
  (a `Promote` makes a new channel, a `Demote` sets nil), so an unchanged `demotec` means the lessor was
  primary, with no Demote, from the first section to the refresh. `!isPrimary()` alone would miss Demote
  then Promote (the review's point 3); the channel check covers it, and refuses that case too, which is
  conservative (the renewal is not acknowledged under the new claim anyway: `leaseRenewAsPrimary` read the
  old one).
- **(ii) `refreshKeepLater` keeps a `forever` expiry.** It also closes this race: L stays `forever` until a
  `Promote`. But `Renew` then reports success on a demoted lessor, and the invariant has to be argued per
  expiry value instead of per primacy epoch.
- **(iii) Read the claim and `Expired` under one lock in `revokeExpiredLease`** (hold `leasePrimaryMu`
  across both, which `leaseDemote` takes). It closes this race, but leaves a finite expiry below s+D+TTL
  on a demoted lessor, so the table's invariant stays false, and it couples the revoke path to the
  promote/demote lock.

**The invariant** the fix restores, stated once: after `Promote(c)` at s, while c is latest, no finite expiry of L on P is below s+D+TTL.

**Why (i) is enough.** The invariant: after a `Promote(c)` at s, while c is the latest claim, no finite
expiry of L on P is below s+D+TTL. The writers of an expiry:
- `refresh`: `Promote` (sets s'+D+TTL under its own, later, claim; the pile-up refresh is never below it,
  `lease-fix7`'s note) and `Grant` on a primary (a new lease, no earlier promise).
- `refreshKeepLater`: `Renew` only, now only under an unbroken primacy. A primary lessor holds no `forever`
  lease (`Promote` refreshes all, `Grant` refreshes, `Recover` runs only on a demoted lessor after
  `lease-fix7`), so it never moves an expiry earlier.
- `forever`: `Demote`, `Grant` on a non-primary, `Recover`'s new leases: never finite.

So after a Demote, L has a finite expiry again only through a `Promote` under a later claim, and a
revocation tagged c is then skipped at apply. A G holding c finds L `forever` (not expired) until then.

Tests on `lease-fix9` (the whole packages, without the test's hooks):
- `server/lease/...`: pass;
- `server/etcdserver`, the whole package: pass;
- `server/etcdserver/apply -run Lease`: pass;
- `etcdutl`: builds and vets;
- `gofmt`: clean.

For the Lean side: `Renew`'s refresh happens only in the primacy epoch its first section saw (same
`demotec`), which discharges review 7505116616's point 3 (Demote, `Promote(c5)`, Demote between the
sections) without the "L stays in the map" witness: the refresh is refused.

## The sweep: a primacy or claim reading and an action in separate lock sections

- `Renew` (`lessor.go:402-476`): fixed here.
- `revokeExpiredLease` (`lease_primary.go:350-354`): claim (atomic) then `Expired` (`le.mu`). Safe after the
  fix: a Demote between them leaves L `forever` until a `Promote` under a later claim, which skips R.
- `lessor.revokeExpiredLeases` (`lessor.go:671-694`): finds expired leases while primary, sends the list
  after unlocking. The list is only a hint; G re-reads the claim and the expiry. Safe.
- Server `revokeExpiredLeases` (`server.go:878-931`): `ensureLeadership`, then goroutines. Advisory only;
  the claim tag decides. Safe.
- `leaseRenewAsPrimary` (`lease_primary.go:256-272`): claim, `Renew`, `waitLeaseAckWindow(claim)`. A
  Demote/Promote in between makes the ack check fail (`leaseClaimMine != claim`). Safe.
- `leaseTimeToLiveAsPrimary` (`:298-337`): claim, `Lookup`, unlocked `Remaining()`, `Demoted()`, ack window.
  Only an answer; any Demote is caught by `Demoted()` or by the ack window. Safe.
- `leasePromote`/`leaseDemote` (`:129-146`): `Promote` before `leaseClaimMine = c`, and `leaseClaimMine = 0`
  before `Demote`. In the gaps a renewal or a G reads the old claim or 0: acknowledged only under c0 within
  δ of c0's confirmation (the normal argument), revocations under c0 skipped. Safe.
- `confirmLeaseClaim` (`:195-204`): check, then `Swap`. A stale confirmation of c stored after a demote is
  never used (no promotion under c again, `lease-fix8`). An older confirmation can overwrite a newer one:
  liveness only.
- `checkpointScheduledLeases` (`lessor.go:698-717`): finds due checkpoints while primary, proposes after
  unlocking. A stale checkpoint only sets `remainingTTL`; checkpointing is off in our deployment (review
  point 4). Not this race's class.
- `Revoke` (`lessor.go:331-370`): map read, then delete in a second section. It is the apply of a committed
  revocation; a claim-tagged one passed the gate on the same apply goroutine, so no `Promote` falls in
  between, and a `Renew` in between sees L expired (or, after a Demote, is now refused). Safe.
- `Grant`, `Checkpoint`, `Promote`, `Demote`, `Recover`: one section each.

## The proof (2026-12-08, pin `84bbc6b`)

`lessor.Renew`'s proof gets the new branch: after the second section's `Lock`, it compares the `demotec` read there with
the one the first section read; on a change it closes the lessor's lock invariant as the not-found branch does and
returns `ErrNotPrimary`, which `Renew.spec` already allows. `Renew.spec` is unchanged; no `sorry`.

## Known limitations (liveness only)

Two rows of the sweep are not races of this class and are left as they are; neither can revoke a lease early or
acknowledge a renewal it should not:
- `confirmLeaseClaim` can overwrite a newer confirmation with an older one (its check, then its `Swap`): a renewal may
  then wait for a fresh confirmation it did not need, or be refused.
- A stale checkpoint only sets `remainingTTL`, and checkpointing is off in the deployment (`LeaseCheckpoint` is
  `Default: false`; `lessorExtra`'s `cp = nil`).

## Why the test needs hooks

A hook-free test cannot hold G between its claim read and its `Expired`: the two reads are adjacent lines, and a
writer holding `le.mu` cannot stall G past a `Demote`, since Go's `RWMutex` lets the waiting reader in before the
waiting writer. Hence the two pause hooks, on the test branches only.

## Upstream

Upstream etcd (`/home/ubuntu/etcd`, `ea8b59433`) has the same two-section `Renew` with `demotec`
(`server/lease/lessor.go:396-454`) and uses `refresh(0)`: a `Renew` across a `Demote` does refresh a
`forever` lease to now+TTL, and returns success (`v3_server.go:529-531` returns it to the client). The
expiry itself breaks nothing upstream: a demoted lessor never looks for expired leases, its revoke
goroutines (`server.go:870-897`) revoke without re-checking expiry, and the next `Promote` overwrites every
expiry. The success is an acknowledgement by a member that knows it is demoted, for as long as the gap
between the sections (a checkpoint's raft request when checkpointing is on). That is the known stale-leader
window (etcd-io/etcd#15247's family: upstream checks leadership once, before `Renew`, and never after), not a
distinct mechanism. Nothing to record in `issues/`.
