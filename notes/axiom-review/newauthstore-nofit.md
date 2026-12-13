# `auth.NewAuthStore.wp_proof` without `authRecordsFit` (#89)

**Retired (2026-12-10):** the axiom `auth.NewAuthStore.wp_proof` was deleted (dead: nothing used it; branch
`nas-delete/2026-12-10`, coordinator-E #92 7591800611; ledger 2026-12-10).

**Target.** The trust-boundary axiom `auth.NewAuthStore.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`), its triple
`auth.NewAuthStore.spec` (`Spec/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`) as restated on
branch `i89-authfit` (`313ac1776d`, head `c29b9bc905`): the pure premise `⌜authRecordsFit⌝` (opaque:
"the auth store's user and role records fit bbolt's value bound") removed from the precondition. The
contracts its post gives were attacked too: `isReqAuth`, `authApplyOk` (= `authApplyOkM .off`, i.e.
`apply.isAuthStore … .off …`, `etcdserver/SnapRO.lean:113`, `apply/Contracts.lean:243`),
`authRecoverOk`, `authCloseOk`. Go: the etcd fork `d60ae05` (`.lake/go-src/etcd`), protobuf-go
v1.36.12, zap v1.28.0, bbolt at `etc/goose.py`'s pin `908460147` (what the translation links and
`examples/go.mod` replaces), go1.27.3. Tests: `examples/axiomcx/newauthstorenofit/` (this branch).

**Verdict.**
- **The #89 change survives.** No path from a large record to a panic or a wrong result was found:
  a record above bbolt's bound makes the backend's put `lg.Fatal` (exit status 1, Go test), and a
  record at the bound is put, committed and decoded by every reader. The premise was not needed.
- **The axiom is false for a reason #89 did not touch (refuted in Go; Lean triple not built).** The
  off-mode admin clauses (`authReqContract`, `authReqContractN`, `Contracts.lean:166-187`) claim no
  panic for **any** request `r : Loc`, and Go panics on two kinds of request:
  1. `r = nil`: `UserGrantRole(nil)`, `UserDelete(nil)`, `RoleGrantPermission(nil)`, `RoleGet(nil)`
     dereference it (`auth/store.go:549`, `:820`, ...): `runtime error: invalid memory address or
     nil pointer dereference` (`TestNilRequestPanics`).
  2. A role name that is not valid UTF-8: `RoleAdd{Name: "\xff"}` succeeds (`authpb.Role.name` is
     `bytes`; its clause `authReqContractN` asks only `n.length ≤ maxKeySize`), `UserAdd{Name: "u",
     NoPassword}`, then `UserGrantRole{User: "u", Role: "\xff"}` appends it to `User.roles`, a proto3
     `string` (`api/authpb/auth.proto:14`): `proto.Marshal` fails and `UnsafePutUser` calls
     `lg.Panic` (`storage/schema/auth_users.go:40-45`): panic `failed to unmarshal 'authpb.User'`
     (`TestInvalidUTF8RolePanics`). This is `nonissues/etcd-auth-putuser-invalid-utf8-role.md`
     (S0's F4), fixed then for the on-mode write contract (`authBatchTxLkR`) but not for the
     off-mode clauses this axiom gives.

  Both are present on `lean` as well (`Contracts.lean`, `SnapRO.lean` unchanged by #89). They are
  not etcd bugs (the apply layer dispatches only a non-nil request, and protobuf-go's `Unmarshal`
  of the raft entry rejects invalid UTF-8): no `issues/` entry; this repository's statement is
  wrong. No Lean counterexample was built (instructed to report first). What it needs: the
  clause's pre, `adminAdmitted .off` (true), `csContractA (Pk B) f …` with a non-nil frozen hook,
  `bkWT`/`bkRT`/`BT`, and `RW` with `rwLens RW (srvRestRW d.γB ∗ authBeOn stl d.be)` (take `RW :=
  srvRestRW d.γB ∗ authBeOn stl d.be`; `authBeOn` is in `NewAuthStore`'s post, `srvRestRW` is the
  writer's whole tracked part with the rest buckets present, which a program booting a backend as
  the server does can hold). The server itself passes `RW = False` (its workload admits no auth
  request), so its exported results use these clauses only vacuously; not checked with
  `etc/tcb-report.py` (no build here).

  **Proposed restatement (not applied):** every request clause takes `r ≠ null` with its fields
  read-only (as `authRoleAddIs`/`userAddReqIs` already do for `RoleAdd`/`UserAdd`), and
  `RoleAdd`'s clause a valid-UTF-8 name (the apply side has it from `apply.irrDecode`'s UTF-8 law, as
  the on-mode store does; the store starts and recovers with no role, so every role a later
  `UserGrantRole` finds came through `RoleAdd`, and `rootRole` is ASCII).

## Attacks on the size question

| attack | result |
|---|---|
| a record over the bound: `RoleGrantPermission` with a key of 2^31 − 32 bytes (role record 2^31 − 17) | `proto.Marshal` succeeds (protobuf-go v1.36.12 has no size error: above `MaxInt32 − 1` the size cache is cleared and recomputed, `internal/impl/encode.go:119-123`); bbolt's `Put` returns `ErrValueTooLarge` (`bucket.go:476-479`, `maxEntrySize = MaxAllocSize − 16`, `:22`); the backend's `UnsafePut` calls `lg.Fatal` (`backend/batch_tx.go:184-186`): **exit status 1, no panic** (`TestHugeRecordFatal`, subprocess) |
| a record exactly at the bound (value 2^31 − 18 with key `r`): put, `ForceCommit`, granted to a user (`refreshRangePermCache` decodes it, `range_perm_cache.go:142`), `RoleGet`, `HasRole`, `RoleList`, `Recover`, a permission check | all succeed (`TestHugeRecordAtBound`): bbolt's commit writes the page (`node.write`'s slices are bounded by `MaxAllocSize`; `tx.write` chunks at `MaxAllocSize − 1`, `tx.go:546`), `proto.Unmarshal` of 2 GiB has no limit on 64-bit |
| `Marshal` failing on size (so `UnsafePutUser`/`UnsafePutRole` `lg.Panic`) | no size failure in protobuf-go (above); the only `Marshal` errors are invalid UTF-8 and required fields (proto3: none): the UTF-8 one is finding 2 |
| `Unmarshal` failing on a big stored record (`unsafeGetUser`/`unsafeGetAllUsers` `lg.Panic`, `auth_users.go:63-70`, `:102-105`) | only records `Marshal` produced are stored; decoded at the bound above |
| the request size bound | irrelevant: the contract takes any request, so a program can pass a 2 GiB key directly; records grow only by a request's payload, and the put is checked before anything else of the request's writes |
| the fatal path's logger (`zapLoggerOrNil lg`) | the fatal is the backend's logger, set non-nil by `backend.New` (`backend.go:224`); the auth store replaces a nil `lg` by `zap.NewNop()` (`store.go:963`); zap's `Fatal` exits even on a Nop logger (`logger.go:289-297`, `check` forcing `WriteThenFatal`) |
| off-mode `HasRole`/`IsAdminPermitted`/permission checks reading a big record | `IsAdminPermitted` and the checks return before reading when auth is off; `HasRole` decodes the user (`TestHugeRecordAtBound`) |
| `Recover` decoding a big record | its pre fixes the new backend's auth buckets to `authBoot`/∅/∅: no record; with one at the bound it decodes anyway (test) |

**Caveat (a pin mismatch, not this axiom's):** the etcd fork's own `server/go.mod` (`d60ae05`) still
replaces bbolt by `19e0771`, which lacks the `maxEntrySize` check: there `Put` accepts a value of
2^31 − 2 bytes whose `Get` or `Commit` then panics (`issues/bbolt-max-value-size-unusable.md`). The
translation and `examples/go.mod` use the bbolt pin `908460147`, which refuses it; a binary built
from the fork's own module would not. (The "2^28" bound in the #89 brief is `3f8520bd`'s, superseded
by `MaxAllocSize − 16` since `c7bf5a9`.)

**Not tried:** the Lean counterexample (above); `authCloseOk`/`isReqAuth` against size (they read no
record); records near the bound under concurrent readers; 32-bit platforms.
