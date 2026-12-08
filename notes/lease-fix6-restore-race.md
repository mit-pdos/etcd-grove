# lease-fix6: a snapshot restore left the lessor primary under a superseded claim (etcd-grove#90)

Found by review (#90, comment 7505116616, point 1). It is a bug in our fork's lease fix, not in upstream
etcd: the claims, `loadLeaseClaim` and `waitLeaseAckWindow` are ours. So it is recorded here, not in
`issues/`. The fix is in fork `upamanyus/etcd`, branch `lease-fix6/2026-12-08` (`ba17ead`, on
`lease-fix5/2026-12-08`, `a854f53`). It holds the fix only. The test and its one hook are on two branches
of their own:
- `lease-fix6-test/2026-12-08` (`c84a083`): the hook and the test on top of the fix (passes);
- `lease-fix6-test-before/2026-12-08` (`43a653a`): the same hook and test on `lease-fix5`, without the fix
  (fails).

## The race (line numbers at `a854f53`)

`applySnapshot` restored the lease store in this order (`server/etcdserver/server.go:1117-1118`):
- first `s.lessor.Recover(newbe, …)`;
- then `s.loadLeaseClaim(newbe)`.

`Recover` (`server/lease/lessor.go:631-640`) rebuilds `leaseMap` from the snapshot's backend
(`initAndRecover`, `:839-866`):
- every lease gets `expiry: forever` (`:857`), where `forever` is the zero time (`:43`);
- it leaves `demotec` alone, so `isPrimary()` (`:268-270`, `demotec != nil`) stays what it was.

`loadLeaseClaim` (`lease_primary.go:104-114`) then sets the latest claim from the snapshot, and demotes
unless that claim is `leaseClaimMine`. So between the two lines a lessor that is primary under a claim
the snapshot supersedes holds the snapshot's leases, primary.

Each step of the reviewer's scenario holds:
1. P proposes claim c' and loses the leadership. `updateLeadership` demotes it (`server.go:787-791`).
2. P applies c' as a follower. `ApplyLeasePrimary` (`lease_primary.go:79-92`) calls
   `leasePromote(c')` (`:117-123`): `Promote` makes `demotec` non-nil and `leaseClaimMine = c'`.
   Q, now leader and not primary, proposes c9 (`leasePrimaryLoop`, `:164-166`).
3. P's `leasePrimaryLoop` confirms c' (`confirmLeaseClaim`, `:183-192`) at reading `a`: its
   linearizable read precedes c9's apply on P.
4. c9 commits; Q applies it, is promoted, and L is granted and applied at g_Q, with expiry
   g_Q+TTL on Q. Q's `Promote` ran before L existed, so it does not extend L by D.
5. P lags and receives a snapshot holding c9 and L. Q stays the leader, so `updateLeadership` does
   not run again: nothing demotes P before `applySnapshot`.
6. A stale forwarder R forwards a renewal of L to P (leasehttp, `server.go:661`). It reaches
   `leaseRenewAsPrimary` (`lease_primary.go:243-262`) while `applySnapshot` is between the two lines:
   - `claim = leaseClaimMine = c'` (`:244`);
   - `Renew` (`lessor.go:401-480`) passes `isPrimary()` (`:403`) and finds L (`:411`);
   - L is not expired, since `Remaining()` of a zero expiry is `MaxInt64` (`lease.go:136-137`), so the checks
     at `:420` and `:460` pass;
   - `refreshKeepLater` (`:473`, `lease.go:98-105`) sets L's expiry to now+TTL (later than the zero
     time) and returns `l.ttl`;
   - `waitLeaseAckWindow(c')` (`lease_primary.go:211-236`) passes: `leaseClaimMine` is still c'
     (`:216`), and the confirmation of c' is less than δ old (`:223`).
7. The renewal is acknowledged at τ0 > g_Q with TTL: its holder is promised τ0+TTL. Q, primary under c9,
   holds L's expiry at g_Q+TTL and revokes it then, before the promise.
   `loadLeaseClaim` then demotes P (c9's number ≠ c'), but the acknowledgement has already been sent.

Without a snapshot, the log's order protects: P applies c9, and is demoted, before L's grant.
The snapshot merges the two, and the restore order put the lessor's leases before the claim.

## The test

The test is `TestLeaseSnapshotRestoreKeepsStalePrimary` (`server/etcdserver/lease_primary_snapshot_race_test.go`).

It builds the snapshot's database as Q's state: claim 2 naming Q (2), and L (TTL 1 s), written to a
member's backend at g_Q, saved as snapshot 10's `.snap.db`.

Member P (1) is set up with:
- a backend, a real lessor and an mvcc store;
- a cluster, an alarm store, a nop transport, a storage recorder and the snapshotter;
- Q as leader.

P applies its claim 1 (`ApplyLeasePrimary(1)`), which promotes it. The test then stores a
confirmation of claim 1 taken now (step 3).

The test calls the real `applySnapshot`. One package-level hook, nil in production, is
`applySnapshotAfterLeaseRecoverTestHook`. It runs in `applySnapshot` just after `lessor.Recover`, and
calls `leaseRenewAsPrimary(L)` there (step 6). After `applySnapshot` returns, the test checks three things:
- claim 2 is the latest;
- P is demoted;
- the renewal was refused with `ErrNotPrimary`.

On `lease-fix6-test-before` (`lease-fix5` plus the test) it fails, three runs out of three:

    lease_primary_snapshot_race_test.go:153: lease 7 renewed and acknowledged by P under its superseded
    claim 1 during the snapshot restore: its holder is promised Dec  8 03:51:09.621373, after Q, primary
    under claim 2, revokes it at g_Q+TTL (Dec  8 03:51:09.602995, 18.377973ms earlier)

On `lease-fix6-test` (`lease-fix6` plus the test) it passes, three runs out of three.

The hook sits after `Recover` on both branches. On the fixed one, the claim is loaded before `Recover`, so the
renewal finds `leaseClaimMine = 0` and is refused at once.

## The fix

`applySnapshot` calls `s.loadLeaseClaim(newbe)` before `s.lessor.Recover(newbe, …)`, not after. The
comment on `loadLeaseClaim` now says so. That is the whole diff (two lines swapped, plus comments).

Why this is enough:
- **Order.** `loadLeaseClaim` reads the claim from `newbe`, already open, and needs nothing that `Recover`
  sets. Unless the snapshot's latest claim is `leaseClaimMine`, it calls `leaseDemote`: under
  `leasePrimaryMu`, `leaseClaimMine = 0` and `Demote` (`demotec = nil`). So by the time any of the
  snapshot's leases is in the map, the lessor is not primary:
  - `Renew` returns `ErrNotPrimary` at `:403`;
  - `leaseRenewAsPrimary` already fails at `:244-246` for a renewal that starts after the demote;
  - `waitLeaseAckWindow` fails at `:216` for one that started before it (that one renewed a lease of the
    old map, which the next primary's `Promote` extended).
- **Nothing promotes in between.** Only the apply loop promotes (`ApplyLeasePrimary`), and the apply
  loop is the one running `applySnapshot`. `updateLeadership` only demotes.
- **The claim is still mine.** The lessor stays primary, and a renewal of a snapshot lease is
  acknowledged only within δ of a confirmation of that claim. The snapshot shows the claim is still the
  latest, so the next claim commits after the confirmation's read, and its holder's `Promote` extends every
  lease applied before it (L among them) by D+TTL. That is the normal argument, unchanged.
- **The Lean side.** The invariant "the lessor is primary only under the latest applied claim, over leases
  applied before that claim's successor" now holds across `applySnapshot`. It is what the law of review
  point 3 needs in the restore window.

Tests on `lease-fix6` (the whole packages, without the test's hook):
- `server/lease/...`: pass;
- `server/etcdserver`, the whole package: pass;
- `server/etcdserver/apply -run Lease`: pass;
- `etcdutl`: builds and vets;
- `gofmt`: clean.

A related observation that is not a safety bug: when the snapshot's claim is mine, the lessor stays primary with the
snapshot's leases at `forever`. It does not expire them until a renewal refreshes them or a later `Promote` does
(liveness only; unchanged by this fix, and so upstream too).

## Upstream

Upstream etcd (`/home/ubuntu/etcd`, main) has the same `Recover` behaviour:
- `server/etcdserver/server.go:1067` recovers with the lessor left primary;
- the recovered leases are `forever`.

It has no claims, `loadLeaseClaim` or acknowledgement window, though. Its primacy is raft leadership,
demoted only by the raft loop, and it makes no promise this window could break beyond the known
stale-leader issues (etcd-io/etcd#15247). Nothing to record there.

## The Lean side (2026-12-08)

The verification pins `ba17ead` (`etc/goose.py`, project etcd). `applySnapshot`'s walk
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/SnapApplyWalk.lean`) now follows the new order:
- the "restoring lease store" log;
- `loadLeaseClaim(newbe)`, its claim read through the new backend's read transaction;
- then the lessor's `Recover`.

The two calls use disjoint resources (the claim load: the meta reader's token, the open's flag and
the claim fields; `Recover`: the lessor's owner state, its buckets and the range deleter's half), so
only their order in the proof changes. `applySnapshot.spec` is unchanged. So is the walk's premise
`hnl` (the image's leased keys' leases are among `Recover`'s live set `Lr`), a pure fact about the
image's history that the order does not touch.

Later: `notes/lease-fix7-restore-own-claim.md` (lease-fix7, `a78cf07`, which demotes before the claim load), `notes/lease-fix8-replay-promote.md`, `notes/lease-fix9-demote-renew.md` (the pin is lease-fix9, `84bbc6b`).
