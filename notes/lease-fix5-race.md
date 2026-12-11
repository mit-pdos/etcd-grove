# lease-fix5: the revoke goroutine's expiry reading raced a renewal (etcd-grove#90)

Found by review (#90, comment 7504486547, point 1). It is a bug in our fork's lease fix, not
in upstream etcd: `revokeExpiredLease` and its claim tag are ours. So it is recorded here, not in `issues/`.
The fix is in fork `upamanyus/etcd`, branch `lease-fix5/2026-12-08`, head `a854f53`: the fix `554fc6d`, on
`lease-fix4/2026-12-07` (`5735cd0`), with `94728676f` (F5, the embed unsaved-WAL fix, lean's pin) merged in.
The verification pinned `a854f53` (`etc/goose.py`, project etcd), then lease-fix6's `ba17ead` on it
(`notes/lease-fix6-restore-race.md`). It holds the fix only: the test and the two pause hooks it
needs are kept out of the verified code (#90, 7504639140), on two branches of their own:
- `lease-fix5-test/2026-12-08` (`6ece95c`): the hooks and the test on top of the fix (passes);
- `lease-fix5-test-before/2026-12-08` (`aac8328`): the same hooks and test on `lease-fix4`, without the fix
  (fails).

## The race (line numbers at `5735cd0`)

`revokeExpiredLease` (`server/etcdserver/lease_primary.go:334`) did the following:
- it read the claim (`:335`);
- it looked the lease up with `Lookup`, which holds `le.mu` only for the map read (`lessor.go:477`);
- it then read `l.Remaining()` with `le.mu` released (`lease_primary.go:339`; the review cites it as `:316`);
- it proposed the revocation tagged with the claim (`:345`).

`Renew` takes `le.mu` (`lessor.go:442`), checks `l.expired()` (`:455`) and refreshes with
`refreshKeepLater()` (`:468`), all in one critical section. The unlocked reading can fall between
that check and that refresh.

The scenario:
1. Member P is primary under claim c2. Its lessor finds lease L expired, and `revokeExpiredLeases`
   spawns the goroutine.
2. The goroutine is delayed before `revokeExpiredLease`: by `ensureLeadership` (`server.go:887`),
   or by the `maxPendingRevokes` slots (`:894`).
3. P's own claim c3 applies. `leasePromote` calls `Promote` (`lease_primary.go:119`), which
   refreshes L (`lessor.go:507`), then stores `leaseClaimMine = c3`.
4. Near L's new expiry e, the goroutine runs: it reads c3, and its `Lookup` returns L before
   a `Renew` takes `le.mu`.
5. That `Renew` passes its locked check at `:455` just before e. The goroutine reads
   `Remaining() ≤ 0` just after e, before the refresh at `:468`.
6. The goroutine proposes the revocation under c3. c3 is still the latest claim, so the applier's
   gate (`apply/uber_applier.go:155`) applies it.
7. Meanwhile `leaseRenewAsPrimary` acknowledges the renewal under c3
   (`waitLeaseAckWindow`, `lease_primary.go:258`).
8. L is deleted before the expiry the renewal promised. A client relying on it sees its keys go
   early; the lease-timing workload's check fails.

The window is between two instructions of `Renew`'s critical section: a preemption or a GC pause
there opens it. `Lookup`'s own `RLock` forces the order in step 4. The goroutine's lookup must
precede `Renew`'s `Lock`, and only its unlocked `Remaining()` can then run while `Renew` holds the lock.

## The test

The test is `TestLeaseRevokeExpiredRacesRenew` (`server/etcdserver/lease_primary_revoke_race_test.go`).
It sets up a member with a node recorder and a pre-filled wait, as `TestPublishV3` does, so the
proposal returns at once and can be read back.

It injects two pauses, each through a package-level test hook that is nil in production:
- `leaseRevokeAfterLookupTestHook` (etcdserver), in `revokeExpiredLease` after it reads the lessor;
- `lease.RenewAfterExpiryCheckTestHook`, in `Renew` between the locked expiry check and the refresh.

The test runs the scenario:
- Claim 1: L is granted with a TTL of 1 s, and the test waits for it to expire.
- Claim 2, P's again: `Promote` with D = 100 ms refreshes L. When L has less than 200 ms left,
  the test calls `revokeExpiredLease` (paused after the lookup).
- The test calls `leaseRenewAsPrimary` (paused after the check), waits until L's expiry passes,
  and releases the goroutine.
- It releases the renewal and gives it a fresh confirmation of claim 2.
- It asserts that the renewal is acknowledged (TTL 1) and that no revocation of L was proposed
  under a claim that is still current.

On `lease-fix5-test-before` (`lease-fix4` plus the test) it fails, three runs out of three:

    lease_primary_revoke_race_test.go:124: lease 2 renewed (TTL 1s) under claim 2, and its revocation
    proposed under the same, still latest, claim: the applier applies it (uber_applier.go's
    LeaseRevokeClaim check), deleting the lease before the renewal's promised expiry

On `lease-fix5-test` (`lease-fix5` plus the test) it passes, three runs out of three.

The test stops at the proposal: it does not apply the revocation. The proposal is enough. The
applier's claim check (`apply/uber_applier.go`'s `LeaseRevokeClaim` test, lines 153-161 at
`f8de9a71d`: a tagged revocation applies iff its claim equals the latest applied claim) passes for a
revocation tagged with the claim that is still the latest. That is the case the test asserts
against: the revocation is tagged with claim 2, and no later claim is ever proposed. So once
proposed, it deletes the lease the renewal was just acknowledged for.

## The fix

`Lessor.Expired(id) bool` (`server/lease/lessor.go`) reports whether a lease exists and is expired,
reading both under `le.mu.RLock`. `revokeExpiredLease` uses it in place of `Lookup` +
`Remaining()`. `FakeLessor` and etcdutl's `SimpleLessor` return false.

Why this is enough: only `Renew` and `Promote` refresh a lease's expiry, and both do it under
`le.mu`. Suppose the goroutine reads "expired" at time t:
- A `Renew` that takes the lock after t sees the lease expired too (time only moves forward). It
  waits on `revokec`/`demotec` instead of refreshing.
- A `Renew` that refreshed before t would have made the reading "not expired".
- A `Promote` after t comes with a later claim. The claim was read before t, so the revocation is
  skipped at apply.

This is what `Renew`'s own comment (`lessor.go:449-454`) already assumed: "a lease that the
revoke loop saw expired is not renewed after it under the same claim". It now holds.

For the Lean side: step (ii) of the design rests on this locked reading
(`Expired`), no longer on `lease_primary.go:339`.

Tests on `lease-fix5` (the whole packages, without the test's hooks):
- `server/lease`, `server/lease/leasehttp`: pass;
- `server/etcdserver`, the whole package: pass;
- `server/etcdserver/apply -run Lease`: pass;
- `etcdutl`: builds and vets.

A related reading that is not a bug: `leaseTimeToLiveAsPrimary` also reads `le.Remaining()`
unlocked. That reading only fills the TTL in an answer. A racing renewal can only make it an
underestimate, which revokes nothing.

## The Lean side (2026-12-08)

`lessor.Expired` is translated with its body (`Code/go_etcd_io/etcd/server/v3/lease.toml`). Its one
spec, `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Expired.lean`, is in `Lookup`'s vocabulary:
- it takes a reader slot `lessorRd`, a lower bound `lessorLb γl m` and `Lease.expired`'s token
  (`levelTok leaseLvl`, the thread bound);
- it returns `false`, or a lease of `id` live in the map from `m` on (`leaseLiveFrom`);
- if it returns `true`, `leasesNoExpiry` is false and real time is past that lease's real-time expiry
  bound (`Lease.expired`'s two facts).

`revokeExpiredLease`'s proof calls it; its spec is unchanged. `FakeLessor.Expired` is names only.

### Levels (open)

`Expired` holds a reader slot of the lessor's lock (its pool at `lessorLvl = 0`) while `expired()`
read-locks the lease's `expiryMu` (its pool at `leaseLvl = 0`). So one thread needs two level-0
tokens at once. `revokeExpiredLease`'s spec gives its thread one (`levelTok 0`), and lends it to the
lessor's pool for the slot. The remaining `levelTok leaseLvl` is a marked `sorry` in
`revokeExpiredLease`'s proof. `Expired.wp_proof` is a `sorry` too: its steps are `Lookup`'s with
`Renew`'s locked `expired()` inside.

Two ways to close it, both for review:
- **Distinct levels.** Put the lease's pool above the lessor's (`leaseLvl = 1`, the lock order
  `le.mu` before `l.expiryMu`). Every caller of `Remaining`/`expired`/`Keys`/`Demoted` then passes a
  level-1 token. `revokeExpiredLease`'s precondition becomes `levelTok 0 ∗ levelTok 1` (the post
  likewise), and its caller (`revokeExpiredLeases`' goroutine) hands over both.
- **Slot-carried tokens.** `lessorRdOf` carries a reader slot of every lease's `expiryMu`. Then no
  spec above the lessor changes, but the lessor's invariant grows.

Later fixes: `notes/lease-fix6-restore-race.md`, `notes/lease-fix7-restore-own-claim.md`, `notes/lease-fix8-replay-promote.md`, `notes/lease-fix9-demote-renew.md` (the pin is lease-fix9, `84bbc6b`).
