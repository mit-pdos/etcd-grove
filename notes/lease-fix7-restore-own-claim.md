# lease-fix7: a restore under the member's own claim revived a lease its revoke loop had found expired (etcd-grove#90)

Found while reviewing `lease-fix6`. It is a bug in our fork's lease fix, not in upstream etcd: the claims,
the claim-tagged revocation and `waitLeaseAckWindow` are ours. So it is recorded here, not in `issues/`.
The fix is in fork `upamanyus/etcd`, branch `lease-fix7/2026-12-08` (`a78cf07`, on `lease-fix6/2026-12-08`,
`ba17ead`). It holds the fix only. The test needs no hook, and it is on two branches of its own:
- `lease-fix7-test/2026-12-08` (`60de261`): the test on top of the fix (passes);
- `lease-fix7-test-before/2026-12-08` (`fe79dd4`): the same test on `lease-fix6`, without the fix (fails).

## The race (line numbers at `ba17ead`)

`lease-fix5` made this hold: "a lease the revoke loop saw expired under claim c is not renewed after
that under c" (`Renew`'s comment, `lessor.go:449-454`). The reason is that only `refresh`/`refreshKeepLater`
move an expiry later, and both run under `le.mu`. `Recover` breaks this. It runs under `le.mu`
too, but it replaces the map (`lessor.go:631-640`) with fresh `Lease` objects whose expiry is `forever`
(`initAndRecover`, `:855-857`). `forever` is the zero time, and `Remaining()` of the zero time is
`MaxInt64` (`lease.go:136-137`). `lease-fix6` demotes before `Recover` only when the snapshot's claim is not
the member's own (`loadLeaseClaim`, `lease_primary.go:111`). Under its own claim the lessor stays primary,
over leases that are never expired.

The scenario:
1. P is primary under its own claim c, as a follower. P proposed c as leader and lost the leadership,
   which demoted it (`server.go:787-791`). It then applied c, which promoted it again (`ApplyLeasePrimary`,
   `lease_primary.go:79-92`).
2. L expires on P. The lessor's run loop sends it to `expiredLeaseC`, and `revokeExpiredLeases`
   (`server.go:877`) passes `ensureLeadership` on a follower. `ensureLeadership` returns true when the
   member is active (`server.go:938-943`): ticks within the last 3 ticks, which a connected follower has.
   `revokeExpiredLease` reads claim c (`lease_primary.go:338`) and `Expired(L)` true (`:342`), then
   proposes R tagged c (`:347-350`). R is forwarded to the leader Q.
3. Q appends R at i_R. Q's latest snapshot S is at i_S < i_R. It is taken at Q's applied index, which
   lags its log. P lags far enough that Q sends it S. S's latest claim is c, and L is live in S.
4. P applies S. `loadLeaseClaim(newbe)` (`server.go:1121`) sees c = `leaseClaimMine`, so it does not
   demote. `Recover` (`:1122`) then installs a new L with expiry `forever`.
5. `leasePrimaryLoop` (`lease_primary.go:160-161`) confirms c. The snapshot's claim is c, so
   `LeaseClaimCurrent(c)` holds (`:185`), and `leaseClaimMine` is c. The linearizable read's index is Q's
   commit index; if R is not yet committed, it is below i_R. A renewal of L arrives (from its holder, or
   a stale forwarder) and goes through `leaseRenewAsPrimary`:
   - it reads c (`:244`);
   - `Renew` passes `isPrimary()` and finds the new L not expired, so `refreshKeepLater` sets now+TTL;
   - `waitLeaseAckWindow(c)` passes.
   The holder is promised τ0+TTL.
6. R commits at i_R, and no claim lies between i_S and i_R. The applier's gate
   (`apply/uber_applier.go:155`) finds c still the latest, and `Revoke` deletes L before τ0+TTL.

What the window needs: no claim may be appended between c and R. The leader proposes its claim
within δ/2 of being elected (it is kicked at `server.go:806-807`, then the ticker runs) unless one
of these holds:
- its proposal is refused with `ErrTooManyRequests`. This happens when its own apply lags its commit by
  more than 5000 entries (`v3_server.go:1066`, `util.go:60-70`), while P's forwarded R enters Q's raft
  directly, as a `MsgProp`, without that check;
- its `leaseClaimMine` is a stale non-zero claim of its own, so the loop confirms and does not propose;
- R reaches it before its claim, just after its election.

These are an overloaded or newly elected leader. The window is narrow, but nothing in the code closes it.

## The test

The test is `TestLeaseSnapshotRestoreRevivesExpiredLease` (`server/etcdserver/lease_primary_restore_expired_test.go`).
It has no hook: the steps run one after another. It sets up the member:
- as `lease-fix6`'s test does: the real lessor, mvcc store, snapshotter, and `applySnapshot`;
- as `lease-fix5`'s test does: a node recorder and a pre-filled wait, so R's proposal returns at once and
  can be read back.

The steps:
- S's database holds claim 1 naming P (1) and L (TTL 1 s), saved as snapshot 10's `.snap.db`.
- P follows Q (2) and applies its claim 1, which promotes it.
- L is granted on P, and the test waits for it to expire.
- `revokeExpiredLease(L)` proposes R under claim 1.
- The test calls the real `applySnapshot`, then stores a fresh confirmation of claim 1.
- The test calls `leaseRenewAsPrimary(L)`. If the renewal is acknowledged while a proposed revocation of L
  is tagged with the still-latest claim, the test fails. Otherwise it requires `ErrNotPrimary`.

On `lease-fix7-test-before` (`lease-fix6` plus the test) it fails, three runs out of three:

    lease_primary_restore_expired_test.go:172: lease 7 renewed and acknowledged (TTL 1s) under claim 1 after
    a snapshot restore, while its revocation, proposed under the same, still latest, claim before the restore,
    is pending: the applier applies it (uber_applier.go's LeaseRevokeClaim check), deleting the lease before
    the renewal's promised expiry

On `lease-fix7-test` (`lease-fix7` plus the test) it passes, three runs out of three. `lease-fix6`'s test
`TestLeaseSnapshotRestoreKeepsStalePrimary` also passes on `lease-fix7` (cherry-picked onto a detached checkout).

## The fix

`applySnapshot` calls `s.leaseDemote()` before `s.loadLeaseClaim(newbe)` and `Recover`. So a restore always
leaves the lessor demoted. `loadLeaseClaim`'s own conditional demote is unchanged: it is the boot path's,
where `leaseClaimMine` is 0. The diff is one line plus comments.

Two options were weighed:
- **(i) Demote on every restore (chosen).** After it, P is primary again only when it applies a new claim
  of its own. So no claim under which P's revoke loop read anything is ever primary again on P. The
  `lease-fix5` invariant then holds across restores without any argument about `Recover`. It also ends
  `lease-fix6`'s liveness remark: a primary lessor never holds the `forever` leases `Recover` makes.
- **(ii) Keep leases that were expired or revoke-pending across `Recover`**, by carrying the old expiries
  over to the new map. This needs more code in the lessor, and a proof that tracks expiries across
  `Recover`, including the leases new in the snapshot. It also leaves the lessor primary over `forever`
  leases.

**The liveness cost of (i) is nil in practice.** Only a follower receives a snapshot, and a follower
primary under its own claim is always a transient state. The leader Q is not primary, because the
latest claim names P. Q's `leasePrimaryLoop` proposes its claim within δ/2 (`lease_primary.go:164-166`),
and that claim would demote P when applied anyway. With (i), P stops acknowledging at the restore
instead of at Q's claim. The renewals in between get `ErrNotPrimary`, and clients retry once Q is
promoted. No expiry is affected: Q's `Promote` extends every lease by D+TTL. P is re-promoted only if
it becomes leader and its own claim applies.

Tests on `lease-fix7` (the whole packages, without the test):
- `server/lease/...`: pass;
- `server/etcdserver`, the whole package: pass;
- `server/etcdserver/apply -run Lease`: pass;
- `etcdutl`: builds and vets;
- `gofmt`: clean.

For the Lean side, `applySnapshot`'s order is now: demote, load the claim, `Recover`. `Recover` runs only
on a demoted lessor (`leaseClaimMine = 0`, `demotec = nil`).

### Why the demotion composes (lines at `a78cf07`)

**It is idempotent with `updateLeadership`'s demotion.** `leaseDemote` (`lease_primary.go:127-135`) takes
`s.leasePrimaryMu`, stores claim `0` in `leaseClaimMine` and calls `lessor.Demote` (`lessor.go:565-581`). That
runs under `le.mu`: it sets every lease to `forever` and clears the checkpoint schedule and the expiry
notifier, and it closes `demotec` only if it is not nil (it then sets it to nil). The raft goroutine's demotion
on a leadership change (`server.go:787-791`) is the same call, and so is `ApplyLeasePrimary`'s for another
member's claim (`lease_primary.go:90`). Two demotions, in either order and on any goroutine, are serialized by
`leasePrimaryMu` and `le.mu`, and leave the same state as one: claim `0`, every lease `forever`, `demotec` nil.

**Nothing between the demotion and `Recover` can promote.** `leasePromote` (`lease_primary.go:118`) has one
caller: `ApplyLeasePrimary`, for this member's own claim (`:88`). That runs on the apply thread, which is the
thread running `applySnapshot`. From the demotion (`server.go:1124`) through `loadLeaseClaim` to
`lessor.Recover`, no claim is applied, so the lessor is demoted when `Recover` brings in the image's leases. It
is promoted again only when this member applies a claim of its own, after the restore. A concurrent
`updateLeadership` can only demote again, which is harmless by the paragraph above.

## Related: `Promote`'s pile-up sort (no bug)

`Promote` (`lessor.go:511-561`) works in three steps:
- it refreshes every lease to s_l + D + ttl_l (`:519`, s_l being the refresh's time);
- it sorts by `Remaining()` (`:532`), with a comparator (`lease.go:150`) that reads two leases' remaining
  time at two instants;
- for piled-up windows, it calls `refresh(delay+extend)` (`:558`), which can move an expiry earlier.

After the first loop, the `Remaining` values are not nearly equal. They are D + ttl_l minus the time
since s_l, so the sort orders by TTL (and by the remaining TTL of checkpointed leases), with the
first loop's order only among equal TTLs.

**A pause can misorder the sort.** A `Less` call whose two reads are g apart compares e_i − t1 with
e_j − t2. It errs only when the true expiries are within g of each other. Every placement pdqsort makes
is decided through a chain of comparisons (pivots, insertion), and the read gaps of distinct calls are
disjoint sub-intervals of the sort. So the output misorders two leases by at most the sort's duration
T1 − T0. A misorder larger than the slack 1/`targetExpiresPerSecond` (1.33 ms at the default rate) does
happen under a pause of that length.

**It never brings an expiry below the first loop's bound.** Take a lease l refreshed at `:558` at time
t ≥ τ_l (τ_l is its reading at `:541`). Its new expiry is t + delay + D + ttl_l, and this is at least
s_l + D + ttl_l iff delay ≥ −(t − s_l).
- If the window's `nextWindow` is base+1 s, then `remaining ≤ nextWindow` gives delay > 0.
- Otherwise `nextWindow` was set at `:557` by an earlier lease p of the window, and the same inequality
  gives delay ≥ 1/target + (e_p − e_b) − (τ_p − τ_b). Here b is the window's base lease and τ_b its
  reading (`:534` or `:542`).

The two readings τ_b and τ_p are taken after the sort, and s_l is taken before it. So
τ_b − s_l > T1 − T0, and τ_p ≤ τ_l ≤ t. The bound fails only if e_b − e_p > 1/target + (τ_b − s_l) >
1/target + (T1 − T0). That is a misorder larger than the sort's duration, which cannot happen. Any pause
that creates a misorder lies between s_l and τ_b, and that pause also adds to the elapsed time the
bound allows. The same holds for pauses in the second loop: they are the τ terms.

So `delay` can be negative (a pause in the second loop longer than 1/target), which answers review
point 4 (`:558`'s negative `delay`). But the expiry it sets is never below s_l + D + ttl_l, the expiry
the first loop gave. Step (iii) holds there. No fix is needed. Snapshotting the expiries before the sort
would make the comparator consistent, but it changes nothing this bound needs.

Upstream's `Promote` (`/home/ubuntu/etcd` `ea8b59433`, `server/lease/lessor.go:480-531`, `lease.go:134`)
has the same code. The same argument covers it, with upstream's `extend` in place of D. Nothing to record
in `issues/`.

The bound in one line: misorders are bounded by the sort's duration, and `s_l` is read before the sort while
`τ_b` is read after it. So `:558`'s refresh never sets an expiry below `s_l + D + ttl_l`. (Section B of #90
7505590901.)

## The Lean side (2026-12-08)

The verification pins `a78cf07` (`etc/goose.py`, project etcd). `applySnapshot`'s walk
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/SnapApplyWalk.lean`) follows the order demote, load the claim,
`Recover`. `leaseDemote.spec` needs only persistent facts the walk already holds (`srvLeaseClaimInv`, the lessor
field, `lessorOk`), so the walk takes it as one more callee (`hLD`). `applySnapshot.spec` is unchanged.


Later: `notes/lease-fix8-replay-promote.md`, `notes/lease-fix9-demote-renew.md` (the pin is lease-fix9, `84bbc6b`).
