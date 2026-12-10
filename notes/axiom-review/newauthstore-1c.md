# `auth.NewAuthStore.wp_proof` as restated by #89 step 1c

**Retired (2026-12-10):** the axiom `auth.NewAuthStore.wp_proof` was deleted (dead: nothing used it; branch
`nas-delete/2026-12-10`, coordinator-E #92 7591800611; ledger 2026-12-10).

Review by the `axiom` skill, 2026-12-05: fresh, by a non-author, of branch `i89-authc` (`cf4ea34b1d`,
the two commits after `e6ff7ee466`), at the etcd pin `d60ae05` (`.lake/go-src/etcd`), Go go1.27.3. Go
evidence only; no Lean run, no Lean counterexample written.

Axiom: `auth.NewAuthStore.wp_proof` (`Proof/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`), its
triple `Spec/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`, and the contracts its post gives:
`isReqAuth` (`etcdserver/InvRequest.lean`), `authApplyOk` = `apply.isAuthStore … .off …`
(`etcdserver/SnapRO.lean`, `apply/Contracts.lean`), `authRecoverOk`, `authCloseOk` (`SnapRO.lean`).
The change under review: (A) `srvRestRW` (the write right `authApplyOk` lends through
`rwLens RW (srvRestRW d.γB ∗ authBeOn stl d.be)`) carries `authRecsOk r`; (B/C) the `HasRole` clause
deleted; (D) the pre's `tp ≠ nil` replaced by `auth.tokenProviderOff tp` (`auth/TokenOff.lean`).

## Verdict

**FALSE (Go).** B/C and D are fixed, and A is fixed for the writer's contents, but not for what the
store's read-transaction readers see. `authRecsOk` is stated of `rbOwn γB r`'s `r`, the backend's
**writer's contents**. `rbOwn` is `rbPart γB ⊤ r` with **any** pending flags: a write may be pending
since the last `Unlock` that was handed the part. `UserGet`, `UserList` and `RoleGet` do not read the
writer's contents. They read through a `ReadTx` (`schema.GetUser`, `GetAllUsers`, `GetRole`:
`storage/schema/auth_users.go:25-30`, `:74-79`, `auth_roles.go:29-34`), which sees the read buffer and
bolt's last commit. A holder of the right can therefore:

1. put garbage under `authUsers`/`authRoles` and `Unlock`. `batchTxBuffered.Unlock`
   (`backend/batch_tx.go:328-360`) writes the put back into the read buffer and does not commit,
   because no delete is pending and the batch limit is not reached;
2. lock again and overwrite (or delete) the record, then **keep the batch lock**. The writer's
   contents now decode, so `authRecsOk` holds and `srvRestRW`, and with it `RW`, can be formed;
3. call the `UserGet` (or `UserList`, `RoleGet`) clause. Its pre (`adminAdmitted .off`, the request
   model, `csContractA` with `Pre = True`, `bkWT`, `bkRT`, `BT`, `RW`) asks nothing that holding the
   batch lock rules out. In Go, `GetUser`'s `ReadTx().RLock()` does not wait for the batch lock. It
   reads the garbage from the read buffer, and `unsafeGetUser` `lg.Panic`s.

Go test `examples/axiomcx/newauthstore1c/`, `TestReadViewGarbageUnderHeldLock`, with a frozen no-op
post-lock hook as `authApplyOk` requires. In 5 runs × 5 cases (`UserGet` after an overwrite or a
delete, `UserList` after an overwrite, `RoleGet` after an overwrite or a delete) it panicked 25 of 25
times, deterministically: `failed to unmarshal 'authpb.User'` / `'authpb.Role'`. This is no etcd bug:
the program writes the auth buckets raw and calls the store while holding the batch lock, which only
the axiom's statement allows.

The Lean triple was not built (the counterexample would need a backend set up from scratch, the
store's post, the hook's persistence and the read token). Every conjunct of the clause's pre was
checked by reading to be satisfiable while the batch lock is held: `batchTxBuffered.UnsafePut.spec`
puts any value and updates `rbPut`; `Unlock.spec` gives back `rbOwnIn`; `LockInsideApply.spec` again;
`csContractA P f True Pk True` with a no-op hook; `srvBkTie` is an equation.

**Proposed minimal restatement (not applied).** Lend the auth buckets **idle** in `authApplyOk`'s lens:
replace `srvRestRW d.γB` there with
`∃ r, backend.rbOwnIn d.γB auth.authBkts r ∗ backend.rbPart d.γB (¬ auth.authBkts ·) r ∗ ⌜restPresent r ∧ authRecsOk r⌝`.
Idle means no pending write, so a read transaction begun later sees `r` there: the Go basis that
`authRecoverOk` already uses. Every writing clause gives the part back idle: each method's `Unlock`
writes back, and commits when a delete is pending (`RoleDelete`, `UserDelete`), the fork's #17119.
The read-only clauses write nothing. The other stores' lenses (`alarmApplyOk`, `clusterApplyRest`)
need not change. Another option is to keep `srvRestRW` and state `authRecsOk` of the idle part only.
Since the server's environment lends no `RW` (`AEnv.RW = False`), the restatement should cost only the
lens's own proofs (`AuthSrv*`, `SnapApplyOptsLemmas`).

## The lead's questions, one by one

- **(B/C) `RoleGet`.** `authApplierV3.RoleGet` (`apply/auth.go:233-242`) is
  `err := IsAdminPermitted(&ai); if err != nil && !HasRole(...)`. In the mode `off`, `IsAdminPermitted`
  returns at `!as.IsAuthEnabled()` with `nil` (`store.go:921-924`), and `&&` short-circuits, so
  `HasRole` is dead in Go too. In Lean, the `ok e'` branch is closed by
  `Hnil : M.isOn = false → err = nil` from the `IsAdminPermitted` clause and the spec's gate
  `adminAdmitted M`. Sound. `HasRole` has no other caller in the server (`grep`).
- **(D) `tokenProviderOff`.**
  - `*tokenNop`/`*tokenJWT`, with any pointer, nil included: `invalidateUser` is empty and does not
    dereference the receiver (`nop.go:25`, `jwt.go:39`).
  - `*tokenSimple`: `invalidateUser` (`simple_token.go:146-158`) reads `simpleTokenKeeper` outside the
    mutex. The admin half is held by the store (consumed by the pre, never returned). The other half
    is in `simpleLk` when a mutex exists. `enable`/`disable` write the field with both halves, under
    the mutex, so no concurrent writer exists: the half is sound. With a keeper set, `simpleOk`'s
    `simpleLk` holds the map and every keeper's `tokens` map (`keeperMap`), which is what the loop and
    `deleteSimpleToken` (`delete(tm.tokens, …)`) touch.
  - Two stores on one simple provider: each needs a half, and with the lock's half that is 3/2, so it
    is impossible with a mutex. Without one (TTL ≤ 0, the keeper `nil` for good) two stores can share
    it, and both `invalidateUser`s return at `nil`: harmless. Two stores on one nop/JWT provider are
    harmless.
  - `struct{ auth.TokenProvider }{}` is not one of the three types, so it is excluded.
  - The proved posts: in Go, `newTokenProviderSimple` (`simple_token.go:262-272`) leaves the keeper
    `nil` at any TTL. `NewTokenProvider` returns it unchanged, or a JWT/nop provider (`store.go`). So
    the TTL ≤ 0 post (half at `nil`) is true; it is proved over the code, not trusted.
  - The store calls nothing else on the provider while disabled: `enable` only on an enabled bucket or
    in `Recover` with `enabled`; `disable` in `AuthDisable`/`Close` only when enabled;
    `assign`/`info` behind `IsAuthEnabled`.
- **(A) Monotonicity: who opens `srvRestRW` and writes the auth buckets.** `etc/tcb-baseline.txt`
  has one axiom among the contracts lending `srvRestRW`: `auth.NewAuthStore`. `NewAlarmStore`, the
  cluster's and `NewLessor` are proved (the lessor writes through its own put right, not
  `srvRestRW`). So no other trusted contract can break `authRecsOk`, and a proved one that opens the
  lens must now give it back (`authRecsOk_insert_ne`).
- **(A) `authRecsOk` of etcd's own writes.**
  - `UserAdd`: `Name`/`Password` are `bytes`, `Roles` empty, `Options` the request's (unknown fields
    valid wire format: `userOptsUfOk`) or a fresh `{}`.
  - `RoleAdd`: `Name` is `bytes`.
  - `RoleGrantPermission`: `Key`/`RangeEnd` are `bytes`; `PermType` is any `int32` (an open enum);
    `Perm == nil` returns `ErrPermissionNotGiven` first.
  - `UserGrantRole`: appends `r.Role`, which is valid UTF-8 by the clause's premise. Go's gRPC decoding
    of a proto3 `string` refuses non-UTF-8, so a client cannot grant a non-UTF-8 role through etcd.
    The root role skips the existence check but is `"root"`, which is UTF-8.
  - `UserChangePassword`, `UserRevokeRole`, `RoleDelete` copy decoded roles.

  Every put goes through `proto.Marshal` of a message rebuilt from these fields. A record decoded
  from `userEncode ur` has no top-level unknown fields (`UnmarshalUser`), so the re-encoded record is
  again `userEncode`'s, and likewise for roles. True of the writer's contents; the gap is the read
  view (verdict).

## Attacks

| # | attack | outcome |
|---|---|---|
| 1 | read view ≠ writer's contents: garbage written back to the read buffer, fixed in a held batch session, then `UserGet`/`UserList`/`RoleGet` (ReadTx readers) | **refutes**: Go panics 25/25 (`TestReadViewGarbageUnderHeldLock`); the clause's pre holds |
| 2 | the same with the batch-lock readers (`RoleList` = `GetAllRoles` under `BatchTx().Lock`; every write method) | deadlock in Go (the batch mutex is not reentrant), not a panic: no counterexample |
| 3 | put garbage, then form `RW` | blocked: `srvRestRW` needs `authRecsOk` of the writer's contents |
| 4 | `Recover` onto a backend whose `authRoles` is garbage (its pre constrains only `auth` and `authUsers`) | `Recover` reads no role (no users); afterwards `srvRestRW` of the new backend needs `authRecsOk`, which the garbage refutes; blocked |
| 5 | a write clause leaves a record outside `authRecsOk` (unknown fields, a non-UTF-8 role, `PermType` out of range, nil `Perm`/`Options`) | blocked by the Go code (above) and the request models |
| 6 | the `auth` bucket's revision (`binary.BigEndian.Uint64` of a short value panics) | no off-mode clause reads it: `commitRevision` uses the in-memory revision; `AuthEnable` is not admitted; `Recover` and `NewAuthStore` constrain it to `authBoot` |
| 7 | the `as.enabled` race: `UserDelete`/`UserRevokeRole`/`RoleDelete` read it without `enabledMu`, `Recover` writes it | excluded: `Recover` needs `authBeOn`, which `RW`'s lens holds exclusively, so it cannot run beside a clause |
| 8 | the permission checks, `IsAdminPermitted` (both clauses), `IsAuthEnabled`, `Revision`, `AuthDisable`, `Authenticate`, `AuthInfoFromCtx` while disabled | return before the backend or the provider (`store.go:337-339`, `868-870`, `921-924`, `305-309`, `1078-1081`); no hook, no closed backend reached |
| 9 | `AuthInfoFromTLS` (works when disabled): `chains[0]` nil, a non-TLS `AuthInfo` | `libCtxOk`'s `peerHeld` admits only grpc's insecure info, so the type assertion fails and it returns `nil`; blocked |
| 10 | `Close` twice, concurrently with a clause | `enabledMu` only, disabled, `nil`: no panic (as `auth-close.md`) |
| 11 | D: provider sharing, the keeper read outside the mutex, nil `*tokenJWT`/`*tokenNop` | blocked (above) |
| 12 | B/C: `RoleGet`'s dead branch | blocked (above) |

## Regressions (all still panic in Go, go1.27.3; each excluded by the new text)

| test | Go | excluded by |
|---|---|---|
| `newauthstorenofit` `TestNilRequestPanics` | PASS (panics) | the request models' `Is r` (not nil), 1b |
| `newauthstorenofit` `TestInvalidUTF8RolePanics` | PASS | `UserGrantRole`'s `utf8Valid`, 1b |
| `newauthstorenofit` `TestHugeRecordFatal`/`AtBound` | SKIP (as before) | `authRecordsFit` |
| `newauthstorereqclause` `TestUndecodableUserRecordPanics` (A) | PASS | `srvRestRW`'s `authRecsOk` (the test commits, `ForceCommit`, so the read view is the writer's contents; with the lock held instead, attack 1) |
| `newauthstorereqclause` `TestUndecodableRoleRecordPanics` (A) | PASS | the same |
| `newauthstorereqclause` `TestHasRoleRunsHookPanics` (B) | PASS | the `HasRole` clause deleted |
| `newauthstorereqclause` `TestHasRoleAfterClosePanics` (C) | PASS | the same |
| `newauthstorereqclause` `TestEmbeddedNilTokenProviderPanics` (D) | PASS | `tokenProviderOff` (a type outside the three) |
| `newauthstorereqclause` `TestListNilOk`, `TestNonUTF8BytesFieldsOk`, `TestLeanUtf8MatchesGo` | PASS | (controls) |
| `newauthstore1c` `TestReadViewGarbageUnderHeldLock` | PASS (panics 25/25) | **not excluded** (the verdict) |

## Not tried

- A Lean counterexample (`Proof/.../axiomcx/newauthstore1c/Main.lean`) and a VM build of `i89-authc`.
- The mode `on` (`authApplyOkM_on`, proved).
- `isReqAuthBound` (not a conjunct of this axiom's post).
- The JWT provider's `info`/`assign` (behind `IsAuthEnabled`).
