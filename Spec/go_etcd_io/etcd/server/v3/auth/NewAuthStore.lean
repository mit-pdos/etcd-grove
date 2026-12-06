/-
`auth.NewAuthStore(lg, be, tp, cost)` (`store.go`): names-only. Lean-first (no Rocq counterpart);
the server-construction unit, stage N0 (2026-10-16, D13: `notes/decisions.md`), for `NewServer`;
an axiom at the trust boundary since unit N4 (2026-10-17, D14d/D14f/D14g), why it is true of the
Go code below.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenOff

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`NewAuthStore(lg, ab, tp, cost)`** over schema's auth backend `ab` wrapping the real
backend `d` (`NewAuthBackend`'s result), its auth buckets as a first start finds them (empty) or
as a restart finds them (the users' and roles' empty, the auth bucket at the boot state a first
start leaves, `authBoot`: restart S5, HS1, below) in a part of any bucket set `S`
containing them (`backend.rbPart d.γB S r`) and in the backend's table (`d.P.has` of each): an auth
store, disabled, with its reader resource `RD`: the request path's contract (`isReqAuth`) and the
apply contract with auth off (`isAuthStore … false`) at the backend's batch lock `Pk` and any frozen
post-lock hook `f` (D14d), one write-back token per write, the reader's open share lent (D14f); the
part comes back **idle** at the auth buckets' new contents (`backend.rbOwnIn d.γB S …`).

Why it is true of the Go code (`NewAuthStore`, `authStore`'s methods, `schema`'s `authBackend`,
at the etcd pin):
* `CreateAuthBuckets` (`LockOutsideApply`, the buckets created, `Unlock`: one write-back): the
  three buckets are schema's `Auth`, `AuthUsers`, `AuthRoles`, in the backend's table (`d.P.has`
  of each, what the backend's `UnsafeCreateBucket` needs; so they are among the backend's tracked
  names, which the post's part names; 2026-11-02, the backend-auth-split stage), then
  `be.BatchTx()`'s `Lock` (`authBatchTx.Lock` is `LockInsideApply`: the post-lock hook not yet
  installed, nil, `plHook d.γB func.nil` borrowed), `UnsafeReadAuthEnabled` (false: the auth
  buckets are empty, the part `backend.rbPart d.γB S r` says so, read through the batch transaction,
  the writer's contents, which the part names; D22, 2026-10-23, until 2026-11-01 the whole writer's
  half `rbOwn`; until D22 the opaque token `bkFresh d.γB "auth"`), the revision (0:
  `commitRevision` puts the revision `1`, so the part is given back with the auth buckets present,
  `auth` holding it: `authBoot`), `refreshRangePermCache` (through the batch transaction: no user
  to decode, no panic), `Unlock` (`authBatchTx.Unlock` is the batch `Unlock`, one write-back, then
  `Commit`, which commits first and does not write back: after the write-back a read transaction
  begun later sees the writer's contents on every bucket, the file header's Go basis, so the part
  is **idle**, `TestBksNewAuthStoreIdle`), `ForceCommit` (likewise none): two write-backs. The pre
  takes four tokens (#89 step 1d.1, 2026-12-05, coordinator-E #89 7444500563; until then two, the
  code's count): the proved backend specs charge one at each of `CreateAuthBuckets`'s `Unlock`, the
  batch `Unlock` and `Commit` of `authBatchTx.Unlock`, and `ForceCommit` (a coarser accounting than
  the code's, as `auth.newAuthStore_on` takes in the mode `on`), over which the constructor is proved.
  `setupMetricsReporter` registers gauge functions that read the revision under its lock.
* (restart S5, HS1, 2026-11-13; drafted in R2d, 2026-11-06, `notes/decisions.md`, "R2d: the server's restart chain") **Two
  cases, one end state.** (1) A first start: the auth bucket empty (`∅`), as above: `enabled`
  false (no `authEnabled` key), the revision `0`, so `commitRevision` runs (in memory `0 → 1`, the
  bucket's `authRevision` put to `1`): the bucket ends at `authBoot`. (2) A restart: the auth
  bucket at `authBoot` (what case (1) left; the image's, `bkRestAt_boot`): `CreateAuthBuckets` is a
  no-op on the existing buckets (schema's `UnsafeCreateBucket` is bbolt's
  `CreateBucketIfNotExists`, `backend/batch_tx.go:136-145`, which returns an existing bucket and
  writes nothing, `bbolt@v1.5.0/bucket.go:230-250`; its `pending++` only schedules a commit), the
  write-backs are the same two; `UnsafeReadAuthEnabled` reads no `authEnabled` key in `authBoot`:
  false; `UnsafeReadAuthRevision` reads `authRevision`, one value, big-endian `1`
  (`schema/auth.go:137-144`): the in-memory revision `1`, as case (1)'s after its commit;
  `Revision() ≠ 0`, so `commitRevision` is skipped and the bucket stays `authBoot`;
  `refreshRangePermCache` reads `authUsers` (empty in both cases, the premise kept as it was: no
  user, so `authRoles`, read only per user, is not read; `range_perm_cache.go:131-150`). So both
  cases end with the store disabled at revision `1` and the auth buckets at
  `authBoot`/`∅`/`∅`: the post is the same. Not covered (excluded by the premise): an
  `authEnabled` key (the premise is equality to `authBoot`, which has none: an enabled store would
  call the token provider's `enable`), a revision other than `0` or `1`, any user or role.
* (#89 step 1c, 2026-12-05; `notes/axiom-review/newauthstore-reqclause.md`, D) **The token provider**
  (`auth.tokenProviderOff tp`, until then only `tp ≠ nil`, false: `struct{ auth.TokenProvider }{}`
  is a non-nil provider whose methods dereference a nil interface): one of the package's three
  providers, which `NewTokenProvider` returns. `NewAuthStore` does not call it while disabled
  (`enable` only on an enabled bucket); the disabled store calls only `invalidateUser`
  (`UserDelete`, `UserChangePassword` of an existing user, `store.go:492`, `:534`, under the batch
  lock, so one at a time): `tokenNop`'s and `tokenJWT`'s are empty (`nop.go:25`, `jwt.go:39`, the
  receiver not dereferenced), `tokenSimple`'s (`simple_token.go:146-158`) reads the keeper field,
  whose admin half the store holds (so no `enable`/`disable` writes it meanwhile), returns on `nil`,
  else takes `simpleTokensMu` (`simpleOk`) and deletes the user's tokens. `Close`, `Recover`,
  `Authenticate`, `AuthInfoFromCtx`, `WithRoot` return before touching the provider while disabled.
* Auth disabled: the permission checks return `nil` (`IsPutPermitted` etc. return early when
  `!isAuthEnabled()`), `IsAdminPermitted` too; only `AuthEnable` enables it, which the contract
  takes only at `on = true`: with `on = false` it stays disabled.
* (#89 step 1d.0, 2026-12-05, coordinator-E #89 7444500563, route B) **The admin clauses are vacuous**:
  the 13 user and role requests', `AuthDisable`'s and `Authenticate`'s take `apply.adminAdmitted M`,
  `False` since then (`AuthEnable`'s was already, its `M.isOn = true`), so nothing is claimed of those
  calls. Until then they were claimed in the mode `off` (`M.isOn = false`), which no closed result used:
  the server's workload admits no admin request (`rqOkM .off` is `rqOk .none`, which admits none). The
  rest of this bullet is why they were true of Go then, kept for when a workload admits admin requests.
  Each write method (the admin requests, `AuthDisable`) takes the batch lock inside the apply
  (`Lock` = `LockInsideApply`: the backend open, a share lent in `mvcc.bkRTx`, and the frozen hook
  run under `Pk`, `srvApi.csContractA Pk f`), puts into the auth buckets (hook buckets for the readers'
  view: unchanged), and unlocks with one write-back (its `Commit` and `AuthEnable`'s
  `ForceCommit` write none back; the backend's specs of `Commit`/`ForceCommit` charge a token, a
  coarser accounting than the code's). Its puts are into tracked buckets (D22, 2026-10-23): each
  write method takes and gives back the tracked buckets' client half (`srvRestRW d.γB`, the
  contract's `RW`), which the server's apply thread never lends (no auth request is admitted). Its
  keys: a new user's or role's name, bounded by the contract (`authReqContractN`,
  `issues/etcd-auth-useradd-long-name-fatal.md`); its values: any size (a record above bbolt's value bound
  makes the backend's put fatal, `lg.Fatal`, an exit: the call does not return,
  `nonissues/etcd-auth-record-too-large-fatal.md`; #89, 2026-12-04: until then the opaque premise
  `authRecordsFit` excluded it, which no proof used). Its requests: each admin request clause takes the
  request `r` read-only and not nil (`apply.authReqContract`'s `Is`), and `UserGrantRole`'s a
  valid-UTF-8 role, which the user record's `Roles` (a proto3 `string`) needs at `UnsafePutUser`'s
  `Marshal` (#89 step 1b, 2026-12-04; `notes/axiom-review/newauthstore-nofit.md`: until then any
  `r`, and `UserGrantRole(nil)` or a grant of a role named `"\xff"` panics). (#89 step 1c,
  2026-12-05; `notes/axiom-review/newauthstore-reqclause.md`, A-D, Go tests
  `examples/axiomcx/newauthstorereqclause/`) (#89 step 1c-A, 2026-12-05) The write right `RW`
  lends the auth buckets idle and decodable (`srvRestRW`: `rbOwnIn` of `auth.authBkts`, `authRecsOk`), so
  what the store's read transactions see decodes; until then any contents with any write pending, which a
  holder of the client half could make undecodable between two calls, or in the read view only under a held
  batch session (every reader of a record `lg.Panic`s; `newauthstore-reqclause.md`, A; `newauthstore-1c.md`). The contract has no `HasRole` clause (until then
  `{{ ⌜adminAdmitted M⌝ }} … {{ True }}`, false: `HasRole` takes the batch lock, which runs the frozen
  post-lock hook, B, and reads the backend, a nil dereference once it is closed, C); its one user,
  `authApplierV3.RoleGet`, does not reach it in the mode `off`.
* The reader resource `RD` is a reader slot of the store's `enabledMu` (a `sync.RWMutex`, made by
  `NewAuthStore`): the lock's slots, one per reader (D14i, 2026-10-17: the request path's and the
  apply thread's each hold one; the Go `RWMutex` panics only beyond `2 ^ 30` readers); likewise of
  `rangePermCacheMu` and (the fork's d52eec43e, D22k (A)) of `beMu`, under which the permission
  checks take their read transaction (`lockedReadTx`) and `Recover` replaces `be`.
* (D22 receiver epochs, S7c, 2026-10-23) `beMu`'s lock holds half of `as.be` (`auth.beP`), the
  caller gets the other (`authBeOn stl d.be`: `ab` wraps `d.be`); the writes read `as.be` (through
  the auth backend's batch transaction), so they write to the backend the caller's half names: the
  apply contract (`authApplyOk`) is for whichever backend that is, given a write right lending that
  half; `Recover` (names-only) needs both halves, the write lock's and the caller's. Until S7c the
  contract was for `d` only, which `Recover` falsifies.
* (D22 J1a, 2026-10-26; `notes/decisions.md`, "D22 J1a"; until then S8d's named premise
  `srvAuthRecoverOk` of `applySnapshot.specSnapM`) **`Recover` on a later backend**
  (`authRecoverOk stl`): `Recover(ab)` (`store.go:399-418`) takes `beMu`'s write lock to set
  `as.be` (the lock's half of `as.be` and the caller's, `authBeOn stl oldbe`, become the new
  backend's), then a read transaction of the new backend (`ReadTx`'s `RLock`/`RUnlock`: with a
  pooled reader's resource and the caller's thread token, `backend.bkRPool`, `threadTok`, its one
  slot borrowed and given back; 2026-11-02, the backend-auth-split stage: until then the reader's
  token `bkRTx` and an open share lent) reading `authEnabled` (absent in an image whose auth bucket
  is `authBoot`: false) and the revision (`setRevision` under its lock), and
  `refreshRangePermCache` over the image's users (none: `authUsers` empty, no decoding, no panic),
  then `enabledMu`'s write lock to set `enabled = false` (the token provider's `enable` not
  called). (The auth-on snapshot plan's P2, 2026-11-03, review R1's F5: the pre takes the auth
  buckets in the new backend's table, `dn.P.has authBI ∧ …`, as this triple's own pre does; without
  it the claim was false at other parameters.) The read transaction sees the image: the pre holds
  **the idle part of the new backend's auth buckets** at `authBoot`/empty (`rbOwnIn dn.γB auth.authBkts r`: no write to them pending
  since the last `Unlock` handed it, so a read transaction sees `r` there, the file header's Go
  basis; `authRoles` is read only per user, and there is none). Until 2026-11-01 the pre held the
  writer's half `rbOwn`, false: a batch deleting `authEnabled` and the users, held across
  `Recover`, puts the writer's contents at `authBoot` while `Recover` reads auth enabled
  (`TestR4RecoverInsidePendingBatch`); another bucket's pending writes do not matter
  (`TestBksRecoverIdleAuthOtherPending`). The store stays disabled, so its contracts above (stated
  for auth off) hold after it, and `RD` names no backend's read right (the checks return before
  reading the backend).
* (R2b-3d stage 5b, 2026-11-05, the user's decision) **`Close`** (`authCloseOk stl`, persistent):
  `Close()` (`store.go:327-335`) takes `enabledMu`'s write lock (made by `NewAuthStore`; the lock is
  only ever held for the length of a method, so no `Close` finds it held for good, and a WP is
  partial anyway), reads `enabled`, false (the store stays disabled: above), so it does not call the
  token provider's `disable()`, unlocks and returns `nil`. It reads nothing else and writes nothing,
  so any number of `Close`s, before or after the other methods, is fine (`TestBksCloseAfterNew`,
  `notes/axiom-review/auth-close.md`).

(errors-is-deadline, 2026-11-23) Since then the errors its contracts promise as `applyErrIs` (the
auth checks' `authApplyErrIs`) also say that the error tree's errors of type
`context.deadlineExceededError` hold `deadlineExceededError{}` (`deTyped`). Go's typing makes this
true of every Go error: `deadlineExceededError` is a field-less struct type, whose only value is
`deadlineExceededError{}`. The model does not type interface values, and `togRPCError` compares the
error with `context.DeadlineExceeded`, so the fact is stated. It was accepted by the coordinator
under the user's approval of the same typing class (2026-11-23), and review was requested on #31.
-/
abbrev auth.NewAuthStore.spec : Prop :=
  ∀ (lg : Loc) (ab tp : GoInterface) (cost : w64) (abl : Loc) (d : mvcc.KBReal)
    (W Pk : IProp GF) (qo : Qp) (S : GoString → Prop) (r : GMap GoString backend.BktData),
  (∀ n, auth.authBkts n → S n) →
  d.P.has mvcc.authBI → d.P.has mvcc.authUsersBI → d.P.has mvcc.authRolesBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg ∗
      auth.tokenProviderOff tp ∗
      ⌜ab = interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.authBackend.ty) #abl⌝ ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"be" abl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      structFieldRef go_etcd_io.etcd.server.v3.storage.schema.authBackend go!"lg" abl ↦□ lg ∗
      backend.isBackend d.γB d.P W Pk d.be ∗ backend.bOpen d.γB qo ∗
      backend.plHook d.γB func.nil ∗ ownToks d.γB.wb 4 ∗ backend.rbPart d.γB S r ∗
      -- (restart S5, HS1, 2026-11-13) the auth bucket a first start finds (empty) or a restart finds
      -- (the boot state a first start leaves, `authBoot`); the users' and roles' as before
      ⌜((r.lookup go!"auth").getD ∅ = ∅ ∨ (r.lookup go!"auth").getD ∅ = authBoot) ∧
        (r.lookup go!"authUsers").getD ∅ = ∅ ∧ (r.lookup go!"authRoles").getD ∅ = ∅⌝ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewAuthStore)) (Val #lg))
      (Val #ab)) (Val #tp)) (Val #cost))
  {{ (st : GoInterface), RET #st; backend.bOpen d.γB qo ∗ backend.plHook d.γB func.nil ∗
      backend.rbOwnIn d.γB S (((r.insert go!"auth" authBoot).insert
        go!"authUsers" ∅).insert go!"authRoles" ∅) ∗
      ∃ (RD : IProp GF) (stl : Loc), ⌜st = auth.authIface stl⌝ ∗ authBeOn stl d.be ∗
      ([∗list] _x ∈ List.replicate (Int.toNat sync.rwmutex.actualMaxReaders) (), RD) ∗
      isReqAuth st RD ∗ authApplyOk stl RD ∗
      authRecoverOk stl ∗ authCloseOk stl }}

end spec

end EtcdGrove
end Perennial
