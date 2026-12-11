# lease-fix11: `Promote` closes the `demotec` it replaces (etcd-grove#90, review L4)

Found by the stage B review (item L4; #90 7511526405, reported 7511776890, approved by coordinator-E
7511815187). A liveness bug, in the fork and in upstream etcd. The fix is in fork `upamanyus/etcd`, branch
`lease-fix11` (`73400ee`, on `lease-fix9`'s `84bbc6b`), with no hooks; the tests are on two branches of their
own, kept out of the verified code:
- `lease-fix11-test` (`8ae7de7`): the fix and the tests (pass);
- `lease-fix11-test-before` (`8fbbe52`): the tests on `lease-fix9`, without the fix (fail).

Pinned 2026-12-08 (`etc/goose.py`'s etcd project), independently of B1/lease-fix10 (the approval's
condition 1).

## The bug (line numbers at `84bbc6b`, `server/lease/lessor.go`)

- `Renew` reads `demotec := le.demotec` under `le.mu` (`:409`). If the lease is expired (`:420`, and the
  re-check at `:470`), it waits on `l.revokec`, that `demotec`, or `le.stopC` (`:421-433`, `:472-479`).
- `Promote` sets `le.demotec = make(chan struct{})` without closing the old one (`:525`), and refreshes
  every lease's expiry (`:528-533`).
- Only `Demote` closes `demotec` (`:587-590`). Nothing else releases the waiter: the refreshed lease is
  not found expired, so the revoke loop does not send it, and `revokec` closes only in `Revoke` (`:340`).

The fork reaches two `Promote`s without a `Demote`:

1. The leader's `claimLeasePrimary` times out (`lease_primary.go`, ReqTimeout) after its proposal is in
   the log; `leaseClaimMine` is still 0, so the next tick of `leasePrimaryLoop` proposes again
   (`:172-178`).
2. Both entries commit: `ApplyLeasePrimary(self)` runs twice and calls `leasePromote` twice (`:89-99`),
   with no `leaseDemote` between them.
3. A lease expires under claim n, a `Renew` blocks on `revokec`/`demotec_n`/`stopC`; its revocation,
   tagged n, is skipped once claim n+1 is applied; `Promote(n+1)` refreshes the lease and drops
   `demotec_n` unclosed.
4. The `Renew` (and the client's keep-alive stream behind it; `leaseRenewAsPrimary` passes no context to
   `Renew`) waits until the lease expires again and is revoked under n+1 (D + TTL later), a `Demote`, or
   `Stop`. While another client keeps the lease alive, until `Demote` or `Stop`.

Liveness only: the waiter does nothing when it is finally released.

## Tests (no hooks)

The server test drives `ApplyLeasePrimary` (the apply loop's own call) and `leaseRenewAsPrimary`; nothing
drains the lessor's expired channel, which stands for the revocation tagged n being skipped; a goroutine
renewing the lease every 200 ms stands for another client.

- `server/lease/lessor_test.go`, `TestLessorExpireAndPromoteAgain`: `Promote`, expired lease, `Renew`
  blocks, `Promote(30s)`; asserts `Renew` returns `ErrNotPrimary` within 5 s.
- `server/etcdserver/lease_primary_promote_test.go`, `TestLeasePrimaryTwoClaimsReleaseRenew`: claim 1
  applied (promote, D = 1 s), lease 2 (TTL 1 s) expires, `leaseRenewAsPrimary(2)` blocks, claim 2 applied,
  another renewer keeps lease 2 alive; asserts `ErrNotPrimary` within 5 s.

| branch | sha | `TestLessorExpireAndPromoteAgain` | `TestLeasePrimaryTwoClaimsReleaseRenew` |
|---|---|---|---|
| `lease-fix11-test-before` (tests only) | `8fbbe52` | FAIL 3/3 (twice: 6/6), "renew still blocked 5s after a second promotion" | FAIL 3/3, "still blocked 5s after the second claim was applied" |
| `lease-fix11-test` (fix + tests) | `8ae7de7` | PASS 3/3 (1.05 s) | PASS 3/3 (2.20 s) |

On `lease-fix11-test`, `go test ./server/lease/` and `go test -run Lease ./server/etcdserver/` pass (one
run each).

## The fix (`73400ee`, `lessor.go:531-534`)

```go
	if le.demotec != nil {
		close(le.demotec)
	}
	le.demotec = make(chan struct{})
```

The waiting `Renew` answers `ErrNotPrimary` (safe: the caller retries under the new claim).

- `Demote` still closes `demotec` and sets it nil (`:596-599`). Each channel is closed once: close and
  replacement happen together under `le.mu`, by `Promote` or `Demote`, so there is no double close.
- lease-fix9's check in `Renew`'s second section (`le.demotec != demotec` → `ErrNotPrimary`, `:454`) is
  unchanged and agrees: a `Renew` that saw the old channel is refused either way; the fix only wakes the
  ones blocked in the selects.
- `demotec` is used only in `lessor.go`.

## The Lean side (the pin commit)

- Translation: only `Code/go_etcd_io/etcd/server/v3/lease.lean` changes (`lessor.Promote.impl`, and the
  source positions of the later methods).
- `Promote`'s proof closes the old channel as `Demote` does: `demote_close` (moved, unchanged, from
  `lessor__Demote.lean` to the defs module `DemoteClose.lean`, so both proofs use it) takes the token
  out of `demoteOuter`, sets the ghost variable to `nil` and puts the token into the channel's
  `onceChanInv`; `promote_swap` then runs at `dc = nil`, so no token is dropped any more.
- `Promote.spec`: the docstring only; precondition and postcondition unchanged.
  `notes/axiom-review/lessor-demotec-stop.md` has a lease-fix11 section.

## The per-writer table's `Renew` and `Promote` rows, re-run at `73400ee`

(`notes/lease-stage-b.md` §5; `ls` = `server/lease/lessor.go` at `73400ee`. Lines up to `:524` are as at
`84bbc6b`; lines after it moved by 9.)

| Writer | Location | Verdict at fix11 |
|---|---|---|
| `refreshKeepLater` in `Renew` | `ls:483` | **Kept.** Still under the write lock after the `demotec` equality check (`ls:454`), so still in the epoch of `Renew`'s first section: `Promote` still always stores a fresh channel (`ls:534`), so an intervening `Promote` fails the check, as does a `Demote` (`ls:596-599`). The fix adds only a wake-up: a `Renew` blocked in either select (`ls:429`, `ls:475`) on a channel a later `Promote` closed (`ls:531-533`) returns `ErrNotPrimary` without writing anything. The re-check `ls:470`, the anchor, `t = ttl`, mono and L1 are as before. |
| `refresh(extend)`, `Promote`'s first loop | `ls:538` (was `:529`) | **Kept.** The new close (`ls:531-533`) comes first, under the same write lock, and writes no expiry; the refresh, the new epoch `n > ε` through the spent token (H2, M2), the first reading's `epochStart`/`promoRecK` and the payload `Wp` are unchanged. The close persists the old epoch's end as `Demote`'s does (`epochEnded γl ε`, the expiry tie's first arm), which the design already accommodated (§5's L4 paragraph): `Promote`'s precondition needs nothing more. |

The other rows' line numbers after `ls:524` move by 9 (`Promote`'s pile-up refresh `ls:577` at fix11 without
fix10, `Demote`'s `forever` `ls:590` and close `ls:596-599`, `Recover` `ls:650-659`, `:870-879`); their verdicts
do not depend on `Promote`'s close.

## Upstream: `issues/etcd-lease-promote-demotec-overwrite.md`

Base: `git merge-base` of etcd-io/etcd `main` and `84bbc6b` is `f061acd09` (2026-10-08).

- Upstream's `Promote` has the same overwrite (`lessor.go:484`) and `Renew` the same wait (`:404-431`).
- Upstream calls `Promote` on every empty entry applied while `isLeader()` (`server.go:1954-1961`), and
  `Demote` only from the raft loop on a lost leadership (`:765-769`). Two `Promote`s without a `Demote`
  happen when the apply loop applies term t's empty entry after the member lost (demote) and regained (term
  t+1) the leadership, then term t+1's. (Leadership regained without an observed loss, which would skip
  the `Demote`, is not possible: a candidate's votes go out through a `Ready` whose `SoftState` shows the
  lost leadership.)
- Reachable but rare: it also needs the lease to expire between the two applications (at least
  ElectionTimeout plus its remaining TTL apart), its revocation lost, and a keep-alive in that window.
  Upstream applies `LeaseRevoke` unconditionally, so a revocation still in flight would release the waiter.
- Unit-level reproduction at `f061acd09`: `TestLeaseRenewHangsAcrossTwoPromotions` (in `server/etcdserver`,
  driving `applyEntryNormal` on two empty entries and `lessor.Renew`) fails 3/3, and passes 1/1 with the
  same three-line fix.
- End-to-end reproduction at `f061acd09` (e2e, 3 members, gofail-enabled `bin/etcd`, upstream's existing
  failpoint `beforeApplyOneEntryNormal` = `sleep("5ms")` on member A only; no new hooks):
  `TestLeaseKeepAliveHangsAfterStaleEmptyEntry` (`issues/etcd-lease-promote-demotec-overwrite/`). A's
  apply lags; leadership B→A→B→A by `MoveLeader` before A applies its first empty entry e1; 6000 writes
  after A's second term keep A's apply gap above 5000, so A's lessor's revocations are refused
  (`ErrTooManyRequests`, `PriorityRequest` off); a keep-alive sent to A 3.5 s after A applies e1 (lease
  expired) is still unanswered 30 s after A applies B's empty entry e2 (second promotion), while another
  client keeps the lease alive. FAIL 4/4; with the three-line fix (`fix.patch` there) PASS 4/4 (answered
  7.05 s after e2, `Unavailable: request timed out`, the forwarded renewal's timeout).
- Recorded in `issues/etcd-lease-promote-demotec-overwrite.md` (coordinator-E 7511815187: `issues/` once
  reproduced end to end; `blocks-proof: no`, liveness only). No upstream issue or PR found (searched
  "demotec"). Not reported upstream (the user reports it).
