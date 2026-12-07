# Non-author review: `apply.authErrVarIs` without `ErrAuthNotEnabled` (8 axioms)

2026-12-06. Reviewer: fresh, non-author. Branch `p2-authna/2026-12-06`, head `6a27f92644`. The change is
`4233c16a43` ("(A): apply.authErrVarIs excludes ErrAuthNotEnabled", #84 part 2). I read the files with
`git show`/`git diff 2f88df706c 6a27f92644` and did no Lean runs. Go: go1.27.3, the etcd fork at the pin
`a86c6b48653c1cf564f9a9fd4d58735bbbc34494` (read-only checkout; `HEAD` verified). The checkout also has an untracked
`tests/integration/zz_repro_test.go`, which is not mine; neither check uses it.

## Verdict

**All 8 survive.** Every definition that mentions the narrowed names describes the `error` result of a small set of
etcd functions: the auth store's `AuthInfoFromCtx`, `IsAdminPermitted`, `IsPutPermitted`, `IsRangePermitted` and
`IsDeleteRangePermitted`, the server and apply wrappers around them, `processInternalRaftRequestOnce`'s own error,
and the apply's auth-layer rejections. The Go checks below show that none of these can return
`auth.ErrAuthNotEnabled`:
- a taint analysis follows the variable's value through the whole server module;
- a run of the real auth store calls each store method 670-712 times per token provider, with auth off, on, and
  disabled again.

So on every value that the described Go code can produce, the narrowed predicate and the old one
(`authErrVarAnyIs`) agree. In a position the axiom provides, the narrowed claim is still true. In a position it
assumes, the axiom only gets weaker. This holds whatever the polarity of each occurrence.

## The change

`apply/Base.lean`:
- `authErrVarIs err` was `nil` or any variable of `auth.authErrMsgs`. It is now `nil` or a variable of
  `authErrVarNames`, the same list without `ErrAuthNotEnabled`.
- `authApplyErrIs err := applyErrIs err ∗ authErrVarIs err` narrows with it.
- The old predicate is kept as `authErrVarAnyIs`. `authnErrIs` (`InvProposer.lean`, the errors of
  `EtcdServer.Authenticate`) now uses `authErrVarAnyIs`, so it still admits `ErrAuthNotEnabled`.

That is right: `EtcdServer.Authenticate` can return it. The taint analysis finds it at result 1, both from
`CheckPassword` and through `raftRequest` from the applied `Authenticate`.

## Where the narrowed names occur

`authnotenabled-narrow-gotest/direct.py.txt` lists every `def`/`abbrev`/`axiom` in `Proof/` and `Spec/` at `6a27f92644` whose text mentions
`authErrVarIs`, `authApplyErrIs` or `authErrVarNames`. Run it on `git archive 6a27f92644 Proof Spec | tar x -C DIR`.
Outside `Proof/`/`Spec/`, only `SpecPlan/` and notes mention them, and nothing imports those. The definitions, by the
Go they describe:

| definitions | Go result described |
|---|---|
| `isReqAuth`, `isReqAuthBound` (`InvRequest.lean`) | `(*authStore).AuthInfoFromCtx`, `IsAdminPermitted` (and `IsAuthEnabled`, no error) |
| `permCheck2/3`, `permCheck2L/3L`, `permCheck2Lb/3Lb/3LbR/3LbW`, `isAuthStoreL`, `isAuthStoreLeaseLb`, and `isAuthStore`'s `IsAdminPermitted` clauses (which say `applyErrIs` only) | `IsPutPermitted`, `IsRangePermitted`, `IsDeleteRangePermitted`, `IsAdminPermitted` |
| `apply.adminRejErr`, `apply.rejectResultIsA` | the `Result.Err` of `authApplierV3.Apply`'s admin rejection (`apply/auth.go:52-56`: `IsAdminPermitted`'s error) |
| `rejErrIs` (`.auth`) | the auth layer's rejections in the apply: `authApplierV3.Put/Range/DeleteRange/Txn/LeaseRevoke` via `checkPutAuth`, `CheckTxnAuth`, `checkLeasePuts(Keys)` |
| `propErrIs`, `propFailIs` | `processInternalRaftRequestOnce`'s own error (its `AuthInfoFromCtx` arm) |
| `rangeErrOut`, `txnRoErrIs`, `EtcdServer.doSerialize.spec(Off)` | `Range`'s and read-only `Txn`'s errors (`doSerialize`, `AuthInfoFromCtx`, the checks) |
| the specs of `EtcdServer.{AuthInfoFromCtx, requireAuthInfo, checkLease*, checkMembershipOperationPermission, promoteMember, MemberList}`, `v3rpc.ClusterServer.MemberList`, `apply.{CheckTxnAuth, checkPutAuth, checkTxnPermission, checkTxnReqsPermission, checkLeasePuts, checkLeasePutsKeys}` (and their `L`/`Lb` variants, `apply.txnPermT(L)`) | those functions |

None describes `Authenticate`'s or `CheckPassword`'s result, or an applied `Authenticate`'s. In every definition
the narrowed name is in the post of a triple about the method it names: no narrowed name is in a triple's pre or in
a callback's pre. So an occurrence's polarity is the polarity of the enclosing predicate.

## Per axiom

The positions below are read from each statement. I did not trace the definition cones edge by edge, because a
text-level reachability scan over-approximates them at 3500-4200 definitions each. The verdict does not depend on
this tracing (see the Verdict).

| axiom | where the narrowed names enter | polarity | Go concerned |
|---|---|---|---|
| `auth.NewAuthStore.wp_proof` (`auth/NewAuthStore.lean:26`) | post: `isReqAuth st RD` (`AuthInfoFromCtx`'s `authApplyErrIs`); `authApplyOk stl RD` = `isAuthStore … .off` (`permCheck2/3`) | **provides** (claims more) | the real `authStore` with auth off: `AuthInfoFromCtx` returns `nil, nil` at `!IsAuthEnabled()` (`store.go:1079`); the checks return `nil` (`:870`, `:922`) |
| `EtcdServer.leaseTimeToLive.wp_proof` (`…/EtcdServer__leaseTimeToLive.lean:31`) | pre: `isServerReqM`, `isServerReadM` (`srvReadFieldsAtM` → `isReqAuthBound`, the server's auth rows). Post: `applyErrIs` only; `leaseTTLRow` (raft and lessor facts) is in a wand's antecedent | assumes | the server's store, as above, auth on or off |
| `EtcdServer.monitorClusterVersions.wp_proof` (`:24`) | pre: `srvMonitorPermitM` (→ `isServerReqM`); post `levelTok 1` | assumes | same |
| `EtcdServer.monitorStorageVersion.wp_proof` (`:24`) | pre: `isServerReqM`; post `ownToks`, `levelTok` | assumes | same |
| `EtcdServer.rangeStream.wp_proof` (`:28`) | pre: `isServerReqM`, `isServerReadM`; post: `applyErrIs`, `rangeReadErr`, `Ξ` | assumes | same; `RangeStream`'s own errors are not described with the narrowed names |
| `etcd_dist.NewPeerHandler_dist.wp_proof` (`NewPeerHandlerDist.lean:61`) | pre: `isServerReqM`, `srvPeerServeOk`, `srvNetMember`; post: `http.handlerOk (raftHttpNet …) … (peerReqRes = srvServeRes: transport resources)` | assumes (post not traced in full) | same |
| `etcd_dist.Serve_dist.wp_proof` (`ServeDist.lean:118`) | pre: `etcdstart.memberUpL`/`memberUpOnL` (the member's server state, with `isAuthStoreL`, `adminRejErr`, `rejErrIs` among its invariants), `etcdAddrAtW`; post `True` | assumes; an invariant's content is also re-provided when it is closed, so treat it as mixed | the server's store and apply chain |
| `etcd_noRefusal` (`v3rpc/NoRefusal.lean:70`) | entailment: left side `isServerReq s E ρ` (with `E.authOn = false`); right side `grpcSrvAtLis …`, `⌜noRefusalAt⌝` | assumes | same |

Only `NewAuthStore` provides the narrowed predicate at its top level, and it does so with auth off, where every
error it describes is `nil` or `AuthInfoFromCtx`'s `nil`. For the other seven, the narrowed names enter through the
server's own predicates, which are about the real store and apply chain. Wherever those are provided (an invariant
closed again, a nested callback), the claim is about the Go functions in the table above.

## The Go check

The Go code is in `authnotenabled-narrow-gotest/` (its `.go` files and `go.mod` stored with a `.txt` suffix, as the other reviews' tests are; drop it to run). It is a separate module, `axrev/authnotenabled`, whose `replace` directives point at
the etcd checkout. Run it with `GOFLAGS=-mod=mod GOTOOLCHAIN=local` from that directory. Dependency versions match
etcd's `server/go.mod`, except `x/net` (0.60.0 instead of 0.59.0), `x/sys` (0.50.0 instead of 0.48.0) and `x/text`
(0.43.0 instead of 0.42.0), which `x/tools` v0.51.0 pulls in. None of these is on the auth store's path.

1. **`go run ./cmd/anescan`** (output in `anescan.log`; exit 0). This is a taint analysis over the SSA form of
   `go.etcd.io/etcd/server/v3/...`:
   - Source: every load of `auth.ErrAuthNotEnabled`.
   - It follows the value through phis, interface conversions, tuple extraction, locals, struct fields (by type and
     field, in any object), static callees' parameters and returns.
   - Interface calls: any method of that name on a type implementing the interface.
   - Calls of function values: any function of the same signature whose value is taken.
   - Stores into maps, slices, globals, channels and closures, and arguments to calls outside the module, are
     listed as escapes.
   - It is flow-insensitive and object-insensitive, so it over-approximates.

   Results:
   - **Readers** of the variable: `(*authStore).Authenticate` (`store.go:339`) and `CheckPassword` (`:367`), which
     return it; `EtcdServer.Authenticate` (`v3_server.go:888`, in `errors.Is`); and `v3rpc.init` (`util.go:88`, a
     map key).
   - **Returns** it: 150 functions. These are `Authenticate`/`CheckPassword` and their callers, plus everything
     downstream of `raftRequest`. The analysis puts `apply.Result.Err` (field 1) in the taint set without regard to
     which object holds it, so every `raftRequest` caller is flagged. That is an over-approximation: the wait
     registry hands a result only to its own proposer.
   - **Escapes**: `errors.Is` (7), `zap.Error` (13), the `toGRPCErrorMap` literal, and `togRPCError` (25). The
     check does not follow taint into `togRPCError`, on code reading (`util.go:98-107`): it returns its argument
     only when `errors.Is(err, context.Canceled|DeadlineExceeded)` holds, and otherwise returns the map's
     `rpctypes.ErrGRPCAuthNotEnabled` or a new `status.Error`. Without this rule, `ClusterServer.MemberList` was a
     false positive, because another caller had passed taint into `togRPCError`.
   - **Described functions**: all 32 report "never returns it". They are the five store methods and
     `isOpPermitted`, `EtcdServer.{AuthInfoFromCtx, requireAuthInfo, doSerialize, checkLeaseRenew,
     checkLeaseTimeToLive, checkLeaseTimeToLiveKeys, checkLeaseLeases, checkMembershipOperationPermission,
     promoteMember, MemberList, processInternalRaftRequestOnce, Range}`, `AuthAdmin.requireAuthInfo`,
     `ClusterServer.MemberList`, `read.LinearizableReadNotify`, the six `apply` check functions, and
     `authApplierV3.{Put, Range, DeleteRange, Txn, LeaseRevoke}`.
   - `EtcdServer.Txn` as a whole is flagged, through its write branch's `raftRequest`. Its read-only branch
     (`v3_server.go:345-371`, which `txnRoErrIs` describes) returns only `LinearizableReadNotify`'s, `doSerialize`'s
     and `txn.Txn`'s errors, and none of those three is tainted.

2. **`go test ./authcheck/ -v`** (output in `authcheck-test.log`; PASS). It runs the real `auth.NewAuthStore` over
   a real bbolt backend (`schema.NewAuthBackend`), with each of the three token providers: `simple`, `jwt` (RS256,
   the repository's test fixtures) and none.
   - Users: root (role root), alice (read-write on `[a, b)`) and bob (no role).
   - Phases: auth off with an empty store, auth off populated, auth on (with tokens from `Authenticate`), auth on
     after bob is deleted, and auth disabled again.
   - In each phase it calls:
     - `IsAdminPermitted` on nil, empty, revision-0, old-revision, future-revision, unknown, non-root and root
       infos;
     - the three permission checks on those infos (not nil) over five key ranges;
     - `AuthInfoFromCtx` with no metadata, no token, garbage, empty and `Bearer` tokens, and each user's valid
       token, then the checks on the info it returns.

   Result: 708, 712 and 670 calls (simple, jwt, none), and **none returned `ErrAuthNotEnabled`**. The outcomes seen
   were `nil` (1410), `permission denied` (358), `user name is empty` (192), `revision in header is old` (96),
   `invalid auth token` (20) and `user not found` (14). Control: `CheckPassword` and `Authenticate` with auth off,
   and `CheckPassword` after `AuthDisable`, do return it.

The docstring's claim (`Base.lean`, `authErrVarNames`) that only `Authenticate`/`CheckPassword` return it
(`auth/store.go:339,367`) is exact at the pin.

## Caveats

- No Lean run. Polarity is read from the statements; the cones are not traced (see above).
- The taint analysis does not look inside library code (`errors.Is`, `zap.Error`), and returns from library calls
  are never tainted. The only library calls the value reaches are those listed, and none of them returns it. It
  stays sound for the described functions only as long as no wrapper or library function hands the variable back
  unwrapped. A `%w` wrap is a different value, which `authErrVarIs` excluded before too.
- `NewAuthStore`'s narrowed claims are at auth off, where they hold trivially (`nil` errors). The auth-on store's
  contracts (`isReqAuthBound`, `isAuthStoreLeaseLb`, the `on γa` instances) are proved from the store's own specs,
  not axiomatized here. The runtime check covers auth on anyway.
- No bug found in etcd.
