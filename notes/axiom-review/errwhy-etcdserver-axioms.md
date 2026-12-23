# The error reasons in the preconditions of four `EtcdServer` axioms (#101 item 6, 2026-12-22)

The axioms: `EtcdServer.monitorClusterVersions.implOk`, `EtcdServer.monitorStorageVersion.implOk`,
`EtcdServer.leaseTimeToLive.implOk` and `EtcdServer.leaseTimeToLive.implOk_peerProto`
(`Proof/go_etcd_io/etcd/server/v3/etcdserver/ImplOk.lean`). Their triples are unchanged; definitions their
preconditions reach say more about a refused put. The two grpc axioms the same work touches are in
`handlerdescs-permdenied-refusals.md`.

## `resultIsWOn` has a mixed sign: who triggers a request's waiter

`resultIsWOn` (what the apply thread hands a waiting proposer; stronger by its new conjunct `putRejTie`, by `adminTieAr`'s
clause that an admin request's error left the state as it was, and by `authnOut` below) is what
`wait.Wait.Register` promises on its channel and what `Wait.Trigger` asks of a non-nil value (`waitTrig`). In the
precondition of `Trigger`'s triple a stronger predicate asks more of the function, so there the axiom claims more than
before. It stays true because none of the four functions triggers a waiter with a value. Every call of `s.w.Trigger`
at the pin (`a6650bcb13a0`, and unchanged at `7231ab3594cd`; paths below `server/etcdserver/`): `configure` (`server.go:1827, 1851`), the apply thread
(`server.go:1996, 2044, 2063`), `processInternalRaftRequestOnce` (`v3_server.go:1120, 1132`, both with `nil`).

| axiom | what the Go function reaches | `Trigger` |
|---|---|---|
| `monitorClusterVersions` | `UpdateClusterVersionIfNeeded` → `UpdateClusterVersion` (`adapters.go`, on a `GoAttach` goroutine) → `updateClusterVersionV3` (`server.go:2364`) → `raftRequest` (`:2383`) → `processInternalRaftRequestOnce` | only with `nil` |
| `monitorStorageVersion` | `UpdateStorageVersionIfNeeded` (`version/monitor.go`): reads the versions and the downgrade info, `schema.UnsafeMigrate` under the backend's lock | never |
| `leaseTimeToLive.implOk`, `implOk_peerProto` | `leaseTimeToLiveAsPrimary` (`lease_primary.go:294`: `waitAppliedIndex`, `lessor.Lookup`, `leaseFreshRead`, `waitLeaseAckWindow`), `waitLeader`, `TimeToLiveHTTP` to another member | never |

A `nil` trigger does not owe `resultIsWOn`: `Trigger`'s precondition has a disjunct for it
(`⌜x = GoInterface.nil⌝ ∗ handoffConsumer γh false ∗ waitRegd γw id γh.takenName`,
`Proof/go_etcd_io/etcd/pkg/v3/wait/Defs.lean:147-149`), which both cleanup calls use.

This is by reading the Go, not proved in Lean. coordinator-E accepted it (#101 7959523635). **Recheck it if any of
these bodies changes.**

## Mixed-sign facts in the wait registry's result

Each fact below is reached by what a waiting request is handed (`resultΨOn`: `resultIsWOn` for the first four, and
`entryWitOn` beside it), so it is on both sides of the four axioms: given to a function that receives
from its registered channel, owed by one that triggers a waiter with a value. When one of them gets stronger, or a new one
is added, check again that none of the four functions triggers with a value (the table above), and add a row here.

| fact | what got stronger | who proves it, for the triggers with a value | approved |
|---|---|---|---|
| `putRejTie` | why a put was refused | the apply thread (`applyEntryNormal`) | #101 7963370450 |
| `adminTieAr` | an admin request's error left the state as it was | the apply thread | #101 7963370450 |
| `apply.authnOut` | `Authenticate`'s error is neither `permissionDenied` nor `userEmpty` (below) | the apply's auth layer | #101 7963370450 |
| `appliedWit` (`#102` item 6) | the entry's index is above the bootstrap log: `boot.length < i` | `applyEntryNormal`, by `boot_lt_index_inv` (`ApplyRDefs.lean`): the bootstrap entries are all configuration changes, and this entry is a normal one | #102 7965720550 |
| `entryWitOn` (`#102` item 9) | this store's log has reached the model's through the entry (`srvApi.kvLogLb E.γs`) | `applyEntryNormal` | #102 7971207627 |

The configuration-change trigger (`server.go:1996`) owes none of them: it is proved from "no request waiter is registered
under a configuration change's id" (`EtcdServer__apply.lean`).

For `entryWitOn` the signs are from the mechanical walk (PolVar, #102 7971172388): it is reached only through
`isServerReqM`, itself only in preconditions, and its wait (`waitInvM` → `isWait`), at `-` through `Register`'s promise and
at `+` through `waitTrig`, `Trigger`'s precondition. The walk does not discharge the `+`; the table of the `Trigger` calls does.

## `authnOut`: `Authenticate`'s error is neither of the two

Besides `putRejTie`, `resultIsWOn` (`ReqOn.lean`) says more without a change of its own text: it contains
`apply.authnOut`, whose error now carries
`⌜e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝`: the apply's `Authenticate` never refuses with those two. In the Go
(paths below `server/`):

- `authStore.Authenticate` returns `ErrAuthNotEnabled`, `ErrAuthFailed`, or what the token provider's `assign` returns
  (`auth/store.go:337-363`); `CheckPassword` returns `ErrAuthNotEnabled`, `ErrNoPasswordUser` or `ErrAuthFailed`
  (`:365-397`).
- The two errors are made only at `auth/store.go:430, 876, 894, 906, 926, 938`, `etcdserver/v3_server.go:586, 618, 714,
  767, 1291` and `etcdserver/api/v3rpc/auth.go:202`. None is on `Authenticate`'s path (`v3_server.go:840-892`), and the
  apply asks no admin permission for it (`etcdserver/apply/auth.go:244-275`).
- The providers' `assign`: `auth/simple_token.go:215-227`, `auth/jwt.go:93-125`, `auth/nop.go:31`.

The same fact is in the token provider's contract (`auth/InvAuth.lean`). Its request-side form `tokenProviderOk` is on the
premise side of the two `leaseTimeToLive` axioms and of `authStore.AuthInfoFromTLS.implOk`. Its apply-side form
`tokenProviderOkA` is at both signs in the two `leaseTimeToLive` axioms, through `srvUberOn` (below). The contract is
proved for the simple provider (`tokenSimple_okA_run`, `auth/TokenKeeperRun.lean`, linked for the server at
`etcdserver/AuthSrvLinked.lean:154`) and for the nop provider (`auth.tokenNop_ok`, `auth/TokenNop.lean`, which no proof
uses).

`grpcErrMapAuthOk` (`v3rpc/Base.lean`) ties the texts of the two errors to their two variables in `togRPCError`'s map
(`etcdserver/api/v3rpc/util.go:78, 85`; `api/v3rpc/rpctypes/error.go:62, 69`). `logUnaryRequestStats.implOk` reaches it
through its precondition `isPkgInit`, on the premise side, with postcondition `True`. The package's initializer proves it.

## `srvUberOn`: what the two `leaseTimeToLive` axioms assume of the uber-applier

`isServerReadM` holds `srvUberOn` (`ServerOnDefs.lean`, through `srvKVInvsU`): from the uber-applier's auth layer (`srvUberBase`), its KV and
admin contracts. The contracts are on the premise side; what `srvUberOn` takes is on the claim side, so where a definition
there got stronger, the axioms claim more. By the mechanical walk:

| on the claim side | who gives it (proved) |
|---|---|
| `srvUberBase`, `authStoreLatestM`, `isAuthStoreL`, `permCheck2L`, `permCheck3L`, `permRefusalL` | the real store's invariant: `apply.isAuthStoreL_of_authInv` (`apply/AuthLatest.lean`), linked at `Results.lean:1237` with the proved `auth_put_permitted_latest` and its siblings |
| `isAuthStepsX` (with `authnOut` at both signs) | the real store's invariant: `apply.isAuthStepsX_of_authInvTBU` (`apply/AuthStepsX.lean`), from the proved specs of the twelve admin methods; linked for the server through `StoreLatest.lean` |
| `tokenProviderOkA` (at both signs; through `adminW`, `auth.tpAdmin`) | the server's construction: `tokenSimple_okA_run`, linked at `AuthSrvLinked.lean:154`, kept by the store as `auth.tpAdmin` (`auth/NewAuthStoreOn.lean`); each admin step gives it back |

`srvUberOn` itself is proved: `srvUberOn_of_kit` (`UberKit.lean`) from `srv_uber_kit_on` (`Results.lean:2005`).

Why the two functions cannot depend on it: only the apply thread uses `s.uberApply` (`server.go:2032`); it is set at
start and when a snapshot is installed (`:406, :1218`). `leaseTimeToLive` calls none of these, proposes nothing, and has
no put path. **Recheck it if `leaseTimeToLive` or the uses of `s.uberApply` change.**

This rests on reading the Go. The new `leaseTimeToLive` axioms could not be derived from the old ones in Lean: `srvUberOn`
old and new are equivalent only through proofs that need instances the axioms do not have (`HasExt` of `reflectExt`,
`clockExt`, `Fs.fsExt` and `idIssueExt`), and those were not added.

## `adminRespRo`: the reply of an admin request has no unknown fields (#102 item 5)

`apply.adminRespRo` (`apply/Chain.lean`: the frozen reply of an admin request that did not fail) now also says that the
reply has no unknown fields at its top level (`apply.topUfNil`). It is what lets etcd's handlers give `grpc.Server.Serve`
the stronger `send` of `send-weak.md`. All four axioms reach it, and nothing else that changed on that branch. By the mechanical
walk, at both signs:

| axioms | reached through | sign |
|---|---|---|
| all four | the wait registry: `waitInvM` → `resultΨM` → `resultIsWOn` → `apply.applyResultIs` → `apply.dispatchAnswer` | both |
| `leaseTimeToLive.implOk`, `implOk_peerProto` | also `srvUberOn`: the uber-applier's contracts (`apply.applierTriples`) and answers (`apply.dispatchAnswer`) | both |

At the premise side the axioms claim less. At the claim side they claim more, and the two arguments above cover it:
none of the four functions triggers a waiter with a value, and `leaseTimeToLive` never uses the uber-applier. The etcd
pin moved on 2026-12-22 (`7231ab3594cd`); it changes only the downgrade requests (`v3_server.go:1267-1285`,
`version/version.go`), so no body in the first table changed, and its line numbers are still right.

Who gives the stronger fact, all proved:

| reply | Go (below `server/`) | proof |
|---|---|---|
| `UserAdd`, `RoleAdd`, `UserGrantRole`, `RoleGrantPermission`, `UserDelete`, `UserChangePassword`, `UserRevokeRole`, `RoleDelete`, `RoleRevokePermission` | a fresh literal in the store (`auth/store.go:470-865`), the header set by the applier (`etcdserver/apply/backend.go:161-265`) | `applierV3backend.<M>.wp_stepX` (`apply/AuthStepsX.lean`) |
| `AuthEnable`, `AuthDisable` | a fresh literal in the applier (`etcdserver/apply/backend.go:143, 148`) | the same, same file |
| `AuthStatus` | the same (`:154`) | `apply.applierV3backend.AuthStatus.wp_proof` |

Each gets it from the freeze lemma of its reply (`apply/AdminReplyRo.lean`): the unknown fields of a fresh struct are nil.

The rows, with their approval, are in `grpc-dec-reuse.md`.

## Known gap: JWT with auth on is covered by no proof

This was so before this change and is so after it. Only `tokenProviderOff_jwt` (`auth/TokenOff.lean`: the provider with
auth off) is proved, and `newTokenProviderJWT.implOk` has postcondition `True`. No closed theorem runs a server with
auth on and the JWT provider, so none relies on its `assign` meeting the contract above.

**Approved:** coordinator-E, 2026-12-22: the eight rows (#101 7963370450), the mode baseline (#101 7963499715).

`EtcdServer.monitorStorageVersion.implOk` was found false as stated for a reason unrelated to this change (an unknown enum in the log and a
cluster version lowered to 3.7, #102 7964333324); the fix is on `p2-dgver/2026-12-22`.
