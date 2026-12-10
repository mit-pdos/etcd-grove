# `auth.NewAuthStore.wp_proof`: the off-mode request clauses after #89 step 1b (fresh review)

**Retired (2026-12-10):** the axiom `auth.NewAuthStore.wp_proof` was deleted (dead: nothing used it; branch
`nas-delete/2026-12-10`, coordinator-E #92 7591800611; ledger 2026-12-10).

**Target.** The trust-boundary axiom `auth.NewAuthStore.wp_proof`
(`Proof/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`, triple in
`Spec/go_etcd_io/etcd/server/v3/auth/NewAuthStore.lean`) at branch `i89-authclause` (`6b1256191b`),
and the contract its post gives in the mode `off`, `authApplyOk stl RD`
(`etcdserver/SnapRO.lean`) = `apply.isAuthStore … .off RW` (`apply/Contracts.lean`), with its admin
request clauses `authReqContract`/`authReqContractN` as #89 step 1b narrowed them: each takes the
apply package's request model for `r` (`apply/InvRequest.lean`, `auth/Requests.lean`: `r ≠ null`, the
fields the method reads `↦□`, `RoleGrantPermission`'s `Perm` nil or `ownPermW`), `UserGrantRole`'s
also `utf8Valid` of the role, `UserList`/`RoleList` `True`. Go: the etcd fork `d60ae05`
(`examples/go.mod`'s pseudo-versions), bbolt and protobuf-go at `examples/go.mod`'s pins, go1.27.3.
Non-author review (helper of the #89 lead, 2026-12-05); the earlier review
[newauthstore-nofit](newauthstore-nofit.md) was read only for its regressions.

## Verdict

**The narrowing does what it says, but the axiom is still FALSE (refuted in Go; Lean triple not
built).** The request models are right: every field each method reads is in its model, nested
`Perm` included; no clause lets a non-UTF-8 string reach `User.roles` through the store's own
methods; `UserList(nil)`/`RoleList(nil)` do not read the request. Three gaps the fix did not touch
(all present on `lean` too) still give no-panic triples for programs that panic:

- **A. The auth buckets' contents are unconstrained.** Every clause lends `RW` with
  `rwLens RW (srvRestRW d.γB ∗ authBeOn stl d.be)`, and `srvRestRW γB = ∃ r, backend.rbOwn γB r ∗
  ⌜restPresent r⌝`: any contents. A program holding the client half (which `NewAuthStore`'s post
  gives back as `rbOwnIn`) may put any bytes into `authUsers`/`authRoles` with the backend's own
  proved put (`batchTxBuffered.UnsafePut.spec`: any value) between two calls. Every reader of a
  record then hits `lg.Panic` (`storage/schema/auth_users.go:56-70`, `:96-105`; `auth_roles.go`
  likewise): `UserGet`, `UserDelete`, `UserChangePassword`, `UserGrantRole`, `UserRevokeRole`,
  another user's `UserAdd` (its `refreshRangePermCache`), `UserList(nil)`, `HasRole`; and with a
  role record `RoleGet`, `RoleList(nil)`, `RoleDelete`, `RoleAdd`, `RoleGrantPermission`. This
  also brings back the non-UTF-8 role the fix meant to exclude: a well-formed `User` whose `roles`
  holds `"\xff"`, put directly, panics the same readers. The docstring's argument ("every role a
  user record holds came through such a grant") assumes only the store writes the buckets, which
  the clauses do not say.
- **B. `HasRole`'s clause takes only `⌜adminAdmitted M⌝`.** `HasRole` (`store.go:1221-1242`)
  locks the batch transaction with `authBatchTx.Lock` = `LockInsideApply`, which runs the post-lock
  hook (`backend/batch_tx.go:111-122`), and `Unlock` writes back and commits; the clause holds no
  `csContractA (Pk B) f …`, no write-back token, no `bOpen` share, for **any** frozen non-nil hook
  `f` that `authApplyOk` quantifies over. A program installs `func() { panic(…) }` with
  `SetTxPostLockInsideApplyHook` (whose spec takes any hook) and freezes it (`plHook_persist`); the
  clause then claims `HasRole` returns. (The real store's own proved `authStore.HasRole.spec` takes
  `csContractA P f Pre Q Post` and two `Wb`: the clause is weaker than what the code needs.)
- **C. Same clause, after `Close`.** With no `bOpen` share in its pre, the persistent clause holds
  after the program closes the backend (it holds the open token's shares); then `HasRole`'s
  `UnsafeRange` dereferences the nil bolt transaction: `invalid memory address or nil pointer
  dereference`.
- **D. `tp` is only `≠ nil`.** `auth.TokenProvider`'s methods are unexported, but a type outside
  the package implements it by embedding the interface: `struct{ auth.TokenProvider }{}` is a
  non-nil `TokenProvider` whose methods dereference a nil interface. `NewAuthStore` does not call it
  while disabled, but `UserDelete` and `UserChangePassword` of an existing user call
  `as.tokenProvider.invalidateUser` unconditionally (`store.go:492`, `:534`): nil dereference. The
  clauses of both (now with their request models) claim no panic.

None is an etcd bug (the server is the only writer of the auth buckets, keeps its backend open
while the store lives, installs a safe hook, and passes `NewTokenProvider`'s result): no `issues/`
entry; this repository's statement is wrong. The server passes `RW = False` (`AEnv.RW`), so its
results use the request clauses (A, D) only vacuously; `HasRole`'s clause (B, C) has no `RW` and is
not vacuous there, though its one user in Go (`authApplierV3.RoleGet`, `apply/auth.go:235`) is not
reached by the admitted workload. Not checked with `etc/tcb-report.py` (no build here).

### Proposed restatement (not applied)

1. **A**: lend `RW` with the auth buckets well-formed: in `authApplyOk`/`authApplyOkM`, lens `RW` to
   `∃ r, backend.rbOwn d.γB r ∗ ⌜restPresent r ∧ authRecsOk r⌝ ∗ authBeOn stl d.be`, where
   `authRecsOk r` says every value of `authUsers` is a `proto.Unmarshal`-able `authpb.User` (roles
   valid UTF-8) and every value of `authRoles` an `authpb.Role` (true of Go given back: the store
   writes only `proto.Marshal`'s output, `UserGrantRole` now with a UTF-8 role). Better: derive the
   off-mode clauses from the proved methods' specs, which tie the buckets to a model `AuthState`
   (`authWR`, `rolesUtf8`), instead of a separate trusted clause.
2. **B, C**: give `HasRole`'s clause the request clauses' shape: pre `⌜adminAdmitted M⌝ ∗
   csContractA (Pk B) f Pre Q Post ∗ bkWT B ∗ bkRT B ∗ BT B ∗ RW`, post `(Post ∨ Pre) ∗ bkRT B ∗ BT
   B ∗ RW` (as `authStore.HasRole.spec` does), so the hook runs under its contract, the backend is
   open, and the records are well-formed (A).
3. **D**: replace `⌜tp ≠ GoInterface.nil⌝` by what `auth.NewTokenProvider`'s post says of its
   result (one of the package's providers), or name a predicate it gives; the server passes that
   result.

Both regressions of the earlier review still pass (`TestNilRequestPanics`,
`TestInvalidUTF8RolePanics`): the fix excludes them.

## Attacks

Tests: `examples/axiomcx/newauthstorereqclause/newauthstorereqclause_test.go` (run:
`cd examples && GOTOOLCHAIN=go1.27.3 go test ./axiomcx/newauthstorereqclause/ -v`, all pass, each
attack test asserting the panic).

| attack | result |
|---|---|
| `r = nil` for each narrowed clause | excluded: every model has `⌜r ≠ null⌝`; `UserList`/`RoleList` (`Is = True`) do not read `r` (`TestListNilOk`: `UserList(nil)`, `RoleList(nil)` succeed) |
| a field the method reads but the model omits | none: `UserDelete`/`UserGet` `Name`; `UserChangePassword` `Name`, `Password`, `HashedPassword`; `UserGrantRole` `User`, `Role`; `UserRevokeRole` `Name`, `Role`; `RoleGet`/`RoleDelete` `Role`; `RoleRevokePermission` `Role`, `Key`, `RangeEnd` (slices `↦*□`); `RoleGrantPermission` `Name`, `Perm` (nil allowed: `store.go:820` checks it, `ErrPermissionNotGiven`) and `Perm`'s `Key`, `RangeEnd`, `PermType` (`ownPermW`); `UserAdd` `Name`, passwords, `Options` (`userOptsAt`) |
| non-UTF-8 into a proto3 `string` through the store's methods | only `User.roles` is a `string` (`api/authpb/auth.proto:14`); reached by `UserGrantRole` (now `utf8Valid`) or copied by `UserChangePassword`/`UserRevokeRole`/`RoleDelete`. Non-UTF-8 user names, passwords, role names, permission keys and an out-of-enum `PermType` are `bytes`/`int32`: `TestNonUTF8BytesFieldsOk` runs them through every writer and reader, no panic |
| Lean `utf8Valid` vs Go's `utf8.ValidString` (what protobuf-go checks) | agree: the Lean `utf8ValidB` transcribed to Go and compared on every string of length ≤ 3 and 4-byte strings over covering byte classes, 16 859 009 strings (`TestLeanUtf8MatchesGo`) |
| **A**: undecodable or non-UTF-8 records put through the backend between calls | **panic** `failed to unmarshal 'authpb.User'`/`'authpb.Role'` in 13 calls (`TestUndecodableUserRecordPanics`, `TestUndecodableRoleRecordPanics`) |
| **B**: a panicking post-lock hook, then `HasRole` | **panic** `post-lock hook` (`TestHasRoleRunsHookPanics`) |
| **C**: `be.Close()`, then `HasRole` | **panic** nil dereference (`TestHasRoleAfterClosePanics`) |
| **D**: `NewAuthStore` with `struct{ auth.TokenProvider }{}`, `UserAdd`, then `UserDelete` / `UserChangePassword` | **panic** nil dereference (`TestEmbeddedNilTokenProviderPanics`) |
| concurrent calls sharing one request (`↦□`) | Go only reads the requests; `UserAdd`'s `Marshal` writes the `Options` message's `sizeCache` atomically (in `userOptsAt`'s invariant) and may lazily set its `state` (atomic in protobuf-go): no Go panic possible |
| password edge cases (`UserChangePassword`: over 72 bytes, bad base64 hash) | errors from `selectPassword`, no panic |
| `bcryptCost` out of range | `NewAuthStore` replaces it by `DefaultCost` (`store.go:967-975`) |
| `AuthDisable`, `Authenticate`, `Close`, `Recover` off-mode | return before touching records or the provider while disabled (`store.go:305-345`); `Recover`'s pre fixes the new backend's auth buckets at `authBoot`/∅/∅ |

## Not tried

- The Lean counterexample. Each attack needs `NewAuthStore`'s pre from a booted backend
  (`backend.New`, `rbPart` of the auth buckets, two write-back tokens), then for B: the hook set and
  frozen (`SetTxPostLockInsideApplyHook.spec`, `backend.plHook_persist`), `authApplyOk` instantiated
  with `RW := srvRestRW d.γB ∗ authBeOn stl d.be` (its `rwLens` is trivial and never consumed), and
  `HasRole`'s clause at pre `⌜adminAdmitted .off⌝` (true); for A: a put into `authUsers` under the
  batch lock before lending `RW`. Not built (no Lean on this machine; the Go evidence is primary).
- `etc/tcb-report.py --roots` for which exported results reach the HasRole clause.
- The on-mode clauses (vacuous by `adminAdmitted`), and `isReqAuth` beyond what the off mode reads.
