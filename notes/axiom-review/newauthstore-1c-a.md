# `auth.NewAuthStore.wp_proof` as restated by #89 step 1c-A

**Retired (2026-12-10):** the axiom `auth.NewAuthStore.wp_proof` was deleted (dead: nothing used it; branch
`nas-delete/2026-12-10`, coordinator-E #92 7591800611; ledger 2026-12-10).

Review by the `axiom` skill, 2026-12-05: fresh, by a non-author, of branch `i89-authca` (`613f0f7497`,
the one commit after `81ddf16344`), at the etcd pin `d60ae05` (`.lake/go-src/etcd`), Go go1.27.3. Go
evidence and reading; no Lean run (no VM build of the branch; the author reports it built).

Statements reviewed (the change: `git diff i89-authc...613f0f7497`):

- `srvRestRW` (`etcdserver/InvRest.lean`), now
  `∃ r, rbOwnIn γB auth.authBkts r ∗ rbPart γB (¬ auth.authBkts ·) r ∗ ⌜restPresent r ∧ authRecsOk r⌝`:
  the auth buckets (`auth`, `authUsers`, `authRoles`) **idle** (no write pending since the last
  `Unlock` handed the part) and **decodable**;
- through it, the trusted `auth.NewAuthStore.wp_proof`'s post `authApplyOk` (`SnapRO.lean`, text
  unchanged: `rwLens RW (srvRestRW d.γB ∗ authBeOn stl d.be)`), and `authApplyOkM`;
- `srvClusterRW` (new) and the lens target of `clusterApplyOk`/`clusterApplyRest`, narrowed to it;
  `clusterApplyRest` is in the post of the premise `bootClusterRows.spec` (`SetDowngradeInfo`'s row
  trusted) and of `bootClusterRowsR.spec`;
- the proved lending lemmas (`srvRestRW_lend`, `srvRestRWH_lens_cluster`, `srvRestRW_alarmLens`,
  `srvRestRWH_lessor`, `srvRestRWH_lessorLens`), read for what they let a lender give back;
- the trust-base change: `opaque auth.userEncode`, `opaque auth.roleEncode` in
  `k8s-all-single-process`.

## Verdict

**Survives** (as far as tried). The refutation of 1c (`TestReadViewGarbageUnderHeldLock`) and the
eight earlier A–D/nofit tests still panic in Go and each is excluded by the new text. Every attack on
the idle-and-decodable lending failed, for one of three reasons: `rbOwnIn`'s flags are reset only by
a proved `Unlock` whose Go code writes the session back (and commits on a pending delete); the
backend's specs refuse the one Go path that breaks "the read view is the writer's" (`UnsafeSeqPut`
into a tracked bucket); and every lender of the right is a proved lemma that gives the auth buckets
back unchanged.

Two side findings, neither a counterexample:

1. **Info (fatal, not panic):** `authRecsOk` does not tie a user record's `Name` to its key. A record
   `userEncode {name := ""}` under the key `u` satisfies it, and `UserGrantRole{User: "u"}` then puts
   the updated record under the empty key. bbolt returns `ErrKeyRequired` and the backend calls
   `lg.Fatal` (`batch_tx.go:183-188`). That is `os.Exit`: `zap.Logger.Fatal`'s post is `False`, and
   by this skill's rules and the earlier reviews (`lessor-apply-ok.md` 5, `openbackend-recs.md`) an
   exit is no counterexample. `TestNameKeyMismatchFatal` reaches it, with a fatal hook that panics.
   If a fatal reachable from a clause is ever to count (as `authReqContractN`'s name bound treats the
   long-name fatal), `authRecsOk` should also say `ur.name = n` (key = name). etcd writes nothing else:
   `UnsafePutUser`/`UnsafePutRole` key the record by its own `Name`. Not proposed as a fix here.
2. **Hygiene (pre-existing, outside the change):** `proto.UnmarshalUser.spec` (`Spec/google_golang_org/
   protobuf/proto/UnmarshalUser.lean`) holds for every `x : auth.UserRec`, including records whose
   roles are not valid UTF-8. No bytes decode to such a record (protobuf-go refuses a non-UTF-8
   proto3 `string`), so for those `x` the triple is false in every interpretation of the opaque
   `userEncode`. It cannot be reached: no spec gives `b ↦* userEncode x` for such an `x` (`MarshalUser`
   requires UTF-8 roles), and `authRecsOk` carries the UTF-8 conjunct, so 1c-A adds no route. Adding
   the premise `∀ r ∈ x.roles, utf8Valid r` to `UnmarshalUser.spec` would make it true outright.
   Recorded for the protobuf trust-boundary owner.

## Coordinator-E's points

### The regressions (go1.27.3, `GOFLAGS=-mod=mod`, the examples' etcd pin)

| test | Go | excluded by (the 1c-A text) |
|---|---|---|
| `newauthstore1c` `TestReadViewGarbageUnderHeldLock` (5 cases) | PASS: panics 5/5 in each of 6 runs | `rbOwnIn γB auth.authBkts r` in `srvRestRW`. The overwrite or delete in the held session makes that bucket's element pending (`rbPut` under the batch lock). Only `Unlock` gives a part back idle (`batchTxBuffered.Unlock.spec`, proved), so `RW` cannot be formed until the session ends, and then the read view is the writer's (control 1 below) |
| `newauthstorereqclause` `TestUndecodableUserRecordPanics` (A, 16 cases) | PASS (panics) | `authRecsOk r`: garbage, or a user record with a non-UTF-8 role, is not `userEncode` of a record with UTF-8 roles |
| `newauthstorereqclause` `TestUndecodableRoleRecordPanics` (A, 5 cases) | PASS | `authRecsOk r` (the role conjunct) |
| `newauthstorereqclause` `TestHasRoleRunsHookPanics` (B) | PASS | the `HasRole` clause stays deleted (1c, unchanged) |
| `newauthstorereqclause` `TestHasRoleAfterClosePanics` (C) | PASS | the same |
| `newauthstorereqclause` `TestEmbeddedNilTokenProviderPanics` (D) | PASS | `auth.tokenProviderOff tp` (1c, unchanged) |
| `newauthstorenofit` `TestNilRequestPanics` (4 cases) | PASS | the request models' `r ≠ null` (1b, unchanged) |
| `newauthstorenofit` `TestInvalidUTF8RolePanics` | PASS | `UserGrantRole`'s `utf8Valid` (1b, unchanged) |
| `newauthstorenofit` `TestHugeRecordFatal`/`AtBound` | SKIP (as before) | `authRecordsFit`; an exit anyway |
| controls (`TestListNilOk`, `TestNonUTF8BytesFieldsOk`, `TestLeanUtf8MatchesGo`) | PASS | — |

### The return path: every method run under the lens ends idle

Each writing method of `authStore` that `authApplierV3` reaches in the mode `off` (`store.go`: `UserAdd`
428, `UserDelete` 473, `UserChangePassword` 502, `UserGrantRole` 544, `UserRevokeRole` 611,
`RoleRevokePermission` 686, `RoleDelete` 724, `RoleAdd` 769, `RoleGrantPermission` 819) does
`tx := as.be.BatchTx(); tx.Lock(); defer tx.Unlock()`. `authBatchTx.Lock` is `LockInsideApply` and
`Unlock` is `batchTxBuffered.Unlock`. So every return, the error returns included, goes through
`Unlock`. A return before any write (`ErrUserNotFound`, `ErrRoleNotFound`, `ErrUserAlreadyExist`,
`ErrPermissionNotGiven`, `ErrRoleNotGranted`, ...) leaves `pending` at 0: nothing pending, and the flags
were `false` on entry. `UserDelete`'s and `UserRevokeRole`'s root checks return before the lock, with
nothing written. `UserGet`, `UserList`, `RoleGet` and `RoleList` write nothing. The only panics on the
paths are the `lg.Panic`s that the earlier premises exclude.

Go check, `TestEveryMethodEndsIdle`: 40 calls, success and every error return listed, plus a
permission with an unknown type, an inverted range and an empty key (the store refuses the last two,
`ErrInvalidAuthMgmt`). After each call, the `ReadTx` view of `authUsers`, `authRoles` and `auth`
(`UnsafeForEach` and single-key `UnsafeRange`, which is how `GetUser`/`GetRole` read) equals the batch
transaction's, and the four readers do not panic. PASS.

### Write-back versus commit (`rbOwnIn` against `batch_tx.go`, `read_tx.go`, `tx_buffer.go`)

`rbOwnIn γ S r` is `rbPartF γ S r (fun _ => false)` (`InvBackend.lean:523`): a quarter of each
tracked bucket's `γ.rbk` element at `(r n, false)`, the flag meaning "no write of a session to it
pending since the last `Unlock` that was handed the part". It is not a trusted claim. The flag is
reset only by `batchTxBuffered.Unlock.spec` (proved over the code), and the read model proves that a
reader with an idle part sees `r` (`IdleRead.lean`, `rtHeld_rbOwnIn_idleNC`). The backend's own
statements are proved (only `newBoltLoggerZap` is an axiom there), so `rbOwnIn`'s meaning is enforced
below the auth axiom. Checked against the Go code all the same:

- `Unlock` (`batch_tx.go:328-360`): if `pending ≠ 0`, it writes the write buffer back into the read
  buffer (`writeback`, `tx_buffer.go:96-115`; non-seq buckets deduped, newest kept, `:107-110`,
  `:214-241`). It commits when `pendingDeleteOperations > 0` (fork #17119, `:355`), and both
  `UnsafeDelete` and `UnsafeDeleteBucket` count (`:418-426`). The commit resets the read buffer
  (`readTx.reset` → `txBuffer.reset`, `read_tx.go:133-138`, `tx_buffer.go:32-40`) and begins a new
  read transaction, so a delete leaves nothing stale behind. `pendingDeleteOperations > 0` implies
  `pending > 0` (both counters are raised together).
- The readers: single-key `UnsafeRange` looks in the buffer first and takes the buffer's value if
  found (`read_tx.go:78-92`); `UnsafeForEach` skips bolt keys that the buffer has (`:54-76`).
- `UnsafeCreateBucket` (no buffer entry, no commit): the read transaction lacks the bucket, and
  `UnsafeRange` returns the buffer only (`:107-113`); the model's `bktOf` sees an uncommitted new
  bucket as empty. Agrees.
- The periodic `Commit` takes the batch lock, so it runs only between sessions, when everything has
  been written back.

Go check, `TestIdleAfterUnlockReadViewIsWriter`: garbage reaches the read buffer (written back) or
bolt (`ForceCommit`). A later session then overwrites it, deletes it, deletes and re-puts it, puts and
deletes it, or deletes and re-creates the bucket (with or without a put), and ends in `Unlock`. This
runs on both buckets, 24 cases. The read view equals the writer's and no reader panics: PASS.
`TestHeldLockIdleAuthReadersOk`: with the batch lock held and only a non-auth bucket written (auth
idle, so `RW` can be formed), `UserGet`/`UserList`/`RoleGet` read the writer's records: PASS.

**The one Go path where "idle" and "the read view is the writer's" part:** `UnsafeSeqPut` marks the
bucket sequential, and `writeback` then does not dedupe it (`tx_buffer.go:101-104`). Two seq puts of one
key in one session leave both entries in the read buffer, oldest first, and `bucketBuffer.Range`'s
`sort.Search` returns the oldest (`:168-179`). After `Unlock` the bucket is idle at the newest value
(decodable) and `UserGet` reads the garbage and panics (`TestSeqPutDuplicateReadView`, PASS = panics).
This is excluded outside the axiom: `batchTxBuffered.UnsafeSeqPut.spec` requires `P.RB bi.name = false`
(no tracked bucket; the auth buckets are tracked, which `restPresent` forces through `rbPartF`'s
"untracked ⇒ absent") and a key above the bucket's buffered keys. etcd seq-puts only `key`.

### No other route hands out the auth buckets pending

- `srvRestRW` is built nowhere in the proofs. The server's `AEnv.RW = srvRestRWH γB H` (`srvEnvOk`)
  is never supplied (as the 1c review found), so a holder is a program that builds it from the
  backend's specs, and that program needs `rbOwnIn` of the auth buckets, which only `New`
  (`rbData` of the file, the readers' view) and `Unlock` give.
- The lenders: `rwLens … srvRestRW` is the target of `alarmApplyOk` and `authApplyOk(M)` only
  (`SnapRO.lean:97,110,119`). `alarmApplyOk` is proved by `NewAlarmStore` through
  `srvRestRW_alarmLens`. The lessor takes `rbPart (· = lease)` (`srvRestRWH_lessor[Lens]`). The cluster
  now takes `srvClusterRW`. All of these go through `srvRestRW_lend`, which is proved: it requires
  `S` disjoint from `auth.authBkts` (`hA`) and gives `rbOwnIn` of the auth buckets back at the same
  `r` (`rbOwnIn_congr` with `m = r` off `L`), with `authRecsOk` by `authRecsOk_congr`.
- Trusted statements mentioning the auth buckets' parts: `NewAuthStore.spec` itself (its pre takes
  `rbPart d.γB S r` and its post gives `rbOwnIn d.γB S …` at the boot contents; not a lender of
  `srvRestRW`) and `authRecoverOk` (takes `rbOwnIn dn.γB auth.authBkts r` of the new backend, at
  `authBoot` with no users, with any roles; `Recover` reads no role when there are no users, and a
  later `RW` of `dn` needs `authRecsOk` again). A claimed part (`rbOwnInR`) has no law back to
  `rbOwnIn` (`InvBackend.lean`, "Forbidden future laws" (i)). After `Close`, `bStopView` can give a
  second client quarter, but every clause takes `bkRT`'s `bOpen`.
- `srvRestOwn` (the RO lens) holds `rbOwnIn` of the cluster buckets and `rbPart (restSet M)`, a quarter
  that cannot coexist with `RW`'s on the same element. That is a vacuity question, not a soundness
  one.

### The cluster narrowing

`isCluster`/`isClusterRest`'s rows (`apply/Contracts.lean:628-697`): `Version`, `ID` (read memory),
`SetVersion` (`MustSaveClusterVersionToBackend`: `cluster`, `schema/membership.go:149-151`),
`UpdateAttributes` (`MustSaveMemberToBackend`: `members`, `:59-61`), `SetDowngradeInfo` (`cluster.go:809-818`
→ `MustSaveDowngradeToBackend`: `UnsafePut(Cluster, …)`, `membership.go:156-166`). Each runs
`LockInsideApply`, whose hook writes `meta` (consistent index) under the batch lock's own resource,
not `RW`. None reads a bucket through a `ReadTx`. So the rows touch only `members`/`members_removed`/
`cluster`, and `srvClusterRW` (their parts, present) is enough. The change lends less, so
`clusterApplyRest` in `bootClusterRows(R).spec`'s post now claims more. That is true of Go: the
trusted `SetDowngradeInfo` row writes only `cluster`. The alarm store (`MustPutAlarm`/`MustDeleteAlarm`,
`alarm` only) keeps the whole `srvRestRW`, and its proof gives the rest back through
`srvRestRW_lend`. `Spec/.../v3alarm/NewAlarmStore.lean` and `Spec/.../lease/NewLessor.lean` are
unchanged by the commit (only the proofs of their lemmas changed, statements kept).

### The opaques `auth.userEncode`/`auth.roleEncode`

`authRecsOk` is true of what etcd writes, given the trusted specs. Every user or role put by an
off-mode clause goes through `UnsafePutUser`/`UnsafePutRole` → `proto.Marshal`. `MarshalUser.spec`
gives `userEncode x` for an owned message with UTF-8 roles and valid `Options` unknown fields
(`UserRec`'s `userOptsUfOk`, which the request model `userOptsAt` carries). `MarshalRole.spec` gives
`roleEncode x` for any role. The roles written are empty (`UserAdd`), the decoded record's (UTF-8 by
`authRecsOk`), or `UserGrantRole`'s `utf8Valid` one. `UnmarshalUser.spec` gives back the record
`authRecsOk` names, so the roles stay UTF-8. Hygiene: see the verdict, point 2.

## Attacks

| # | attack | outcome |
|---|---|---|
| 1 | 1c's read-view attack (write back garbage, fix it in a held session, read) | blocked: the held session's write makes the bucket pending, no `rbOwnIn`, so no `RW` |
| 2 | the same, but the fixing session ends in `Unlock` (garbage only written back, or committed; overwrite, delete, delete+put, put+delete, bucket delete+create) | blocked by Go: the read view equals the writer's (24 cases, `TestIdleAfterUnlockReadViewIsWriter`) |
| 3 | hold the batch lock with the auth buckets idle (other buckets written), form `RW`, call the `ReadTx` readers | no panic: the read buffer is the writer's on the auth buckets (`TestHeldLockIdleAuthReadersOk`); the batch-lock readers and writers deadlock (not a panic) |
| 4 | duplicate keys in the read buffer through `UnsafeSeqPut` | **panics in Go** (`TestSeqPutDuplicateReadView`); excluded by `UnsafeSeqPut.spec`'s `P.RB = false` (the auth buckets are tracked) |
| 5 | a method's error return leaves a write pending | blocked: `defer tx.Unlock()` on every writing method; 40 calls checked (`TestEveryMethodEndsIdle`) |
| 6 | a lender (alarm, lessor, cluster) gives the auth buckets back changed or pending | blocked: `srvRestRW_lend` (proved) gives them back at the same `r`, idle |
| 7 | reset a flag without `Unlock` (claim, `bStopView`, `Unlock.bare`) | blocked: no law from a claimed part back; `Unlock.bare` makes nothing idle; the clauses need `bOpen` |
| 8 | auth buckets untracked, so `rbOwnIn` and `authRecsOk` vacuous | blocked: `restPresent` makes them present, and `rbPartF` makes an untracked name absent |
| 9 | a record whose `Name` differs from its key (empty `Name`) | `lg.Fatal` (exit), not a panic (`TestNameKeyMismatchFatal`, fatal hook panicking); info, verdict point 1 |
| 10 | a role with odd permissions (inverted range, empty key, `"\x00"` range end, an unknown type): through a clause, then written raw (decodable, so `authRecsOk` holds), followed by write clauses that rebuild the range-permission cache (`refreshRangePermCache` → `getMergedPerms` → `adt.IntervalTree.Insert`) | no panic: the store refuses the first two through `RoleGrantPermission` (`ErrInvalidAuthMgmt`); written raw, `UserAdd`, `UserGrantRole`, `RoleGet`, `RoleRevokePermission`, `UserChangePassword` and `RoleDelete` all return (`TestRawOddPermissionsNoPanic`) |
| 11 | the cluster's rows write outside `srvClusterRW` | blocked: they write `members`/`cluster` only (above) |
| 12 | `UnmarshalUser.spec` at a non-UTF-8 record | unreachable (no source of `userEncode` of one); hygiene, verdict point 2 |

## Not tried

- A Lean run of `i89-authca` (VM), and any Lean counterexample.
- The permission checks (`IsPutPermitted`, ...) in the mode `on` over a raw odd role (the mode `off`
  returns before the cache).
- The mode `on` (`authApplyOkM_on`, proved; its clauses are vacuous by `adminAdmitted`).
- `Defrag` and the backend's `Snapshot` run between two clauses (both take the batch lock; not
  expected to change the logical view).
