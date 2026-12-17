# #94: the interim `etcd_dist` axioms' pin rows (pindist, 2026-12-16)

Scope: the `dyn`/`dyn-cb` rows of the eight interim client/serve axioms of `etcd_robust`'s line,
`etcd_dist.{Serve_dist, Watch_dist, RequestProgress_dist, authd.WatchOn_dist,
authd.Lease_{Grant,Leases,Revoke,TimeToLive}On_dist}.wp_proof`: 390 lines on `lean` `f9681f84e33`, 376 after the
queued branches (p2-pindyn's `grpcResolverCCOk` pin clears `.UpdateState`/`.ParseServiceConfig` on seven of them).
Coordinator-E's ruling (#94 7757790827): **(ii)** pin the rows that come from values these axioms produce; **(i)** leave the
rows that come from caller-supplied specs, which go when the axioms are proved. `bootstrap.wp_proof_dist` (the bootstrap
rows: p2-pindyn's and p2-pinS's boot helpers) and `etcd_noRefusal` (p2-pinS) are not in this batch.

## How every row was classified

A scratch copy of the gate (`etc/PinCheck.lean` with a definition trail recorded at each positive interface-method
occurrence; `/shared/tmp/ps2/pindist/tool/PinTrail.lean`, output `trail1.jsonl`, run on lean `f9681f84e33`) gives, for
every occurrence behind a row, the path from the statement. A triple unfolds as `∀ Φ, P -∗ (∀ v, Q -∗ Φ v) -∗ WP`, so an
occurrence is in the **post** (`Q`: a value the axiom produces) or in the **precondition** `P` (what the caller supplies).
Result (`/shared/tmp/ps2/pindist/classify.txt`, every row with its sources):

| axiom | rows | from the post (produced) | from the precondition (caller-supplied) |
|---|---|---|---|
| `Serve_dist` | 82 | 0 (post `True`) | 82: `memberUpL`/`memberUpOnL` (the started member: backend, mvcc, scheduler, contexts, apply/auth/lessor/raft reps), `isPkgInit` |
| `Watch_dist` | 42 | 2: `.Is`, `.Error` (the elements' close error, `watchStateElemP` → `closeErrOk` → `statusErrOk`) | 40: `watchClientAt` (the client's conn, interceptors, streams, credentials, resolver, and the members' server facts behind `wgsGuard`), `isPkgInit` |
| `RequestProgress_dist` | 42 | 2: `.Is`, `.Error` (the returned error, `statusErrOk err`) | 40: `watchClientAt`, `isPkgInit` |
| `authd.WatchOn_dist` | 42 | 2: `.Is`, `.Error` (as `Watch_dist`) | 40: `watchUserAt`, `isPkgInit` |
| `authd.Lease_{Grant,Leases,Revoke,TimeToLive}On_dist` | 4 × 42 | 0 (the posts name no interface method: `err ≠ nil` carries no spec) | 42 each: `leaseUserAt`, `isPkgInit` |

`.Error` of the three is also claimed (`dyn`) inside the caller-supplied rep (`fmtErrorOk` of bbolt's package facts, under
the members' mvcc read supply in `watchClientAt`/`watchUserAt`), so its line stays whatever the post says; `.Is` comes only
from the post. A row is keyed by method name, so a row whose name also occurs in a precondition cannot clear by a pin of
the post. No row has only typed occurrences: no class added to an axiom clears a line (the typed unpinned entries, all
names-only, are `rpctypes.EtcdError.Is` (no such method: p2-pinwcls2's guard rule), `errInvalidUTF8.Error`,
`bcrypt.InvalidCostError.Error`, `*errors.errorString.Unwrap` (no such method), `*http.Transport.RoundTrip` (pre)).

## (ii) The produced values: the error's dynamic type, at the value

The produced error is, in all three, one whose type is in etcd's client error types `clientErrTys` (`*status.Error`,
`rpctypes.EtcdError`, `*errors.errorString`, `context.deadlineExceededError`):

- **`Watch_dist`/`WatchOn_dist`'s close error.** Already claimed: `closeErrOk err` holds `closeErrP err`, whose `clientErr`
  says `ii.ty ∈ clientErrTys` (k8s 7e-1, approved by etcd-grove-81; Go evidence in `ClientErr.lean`'s `clientErrTys`
  docstring, `examples/k8s/etcd3`'s `TestClientErrorTypes`). Nothing new is claimed; the gate does not read a list
  membership. The close error's sources at the pinned fork (`3196456127`, `client/v3/watch.go`): `:469`
  `v3rpc.Error(errors.New(resp.CancelReason))` (`rpctypes.Error`, `api/v3rpc/rpctypes/error.go:256-272`: `nil`, its
  argument, or an `EtcdError`); `:526`/`:549`/`:679`/`:683` the run's error: `newWatchClient`'s (`openWatchClient`,
  `:1058-1078`: `w.ctx.Err()`, the last `Watch` call's error, `v3rpc.Error(err)`) or a `Recv` error (`:679`) of etcd's
  stream (grpc's `toRPCErr`/`status` errors or `io.EOF`, through `retry_interceptor.go`'s stream, whose own errors are
  `status.Error`s: `:135`, `:327` with `contextErrToGRPCErr`, `:364-373`; the rest k8s 7e-1 covers).
- **`RequestProgress`'s result.** New claim. `client/v3/watch.go:413-444` returns on five paths: `errors.New(...)` (`:419`,
  an `*errors.errorString`: go1.27.3 `errors/errors.go:64-66`); `nil` (`:434`); `ctx.Err()` (`:436`, reached only when
  `ctx.Done()` is closed: the precondition's `context.isContext ctx cs` gives `isCtxErr err`, `context.Canceled` (an
  `*errors.errorString`, go1.27.3 `context/context.go:168`) or `context.DeadlineExceeded` (`deadlineExceededError{}`,
  `:172-178`)); `wgs.closeErr` (`:439`, the stream's close error: the value the stream's closing responses carry, `:366`,
  `:381`, `:500`, as above); the recursive call (`:442`). Every path's type is in `clientErrTys`.

The change (ledger 2026-12-16, "the client errors' dynamic types, at the value"):
- `clientErrTyOk err` (`Proof/go_etcd_io/etcd/client/v3/ClientErr.lean`): `⌜err = nil⌝ ∨` for each `T` of `clientErrTys`,
  `∃ v, ⌜err = interface.mkOk T v⌝ ∗ statusErrOk (interface.mkOk T v)`. It is `statusErrOk err` with the type in
  `clientErrTys` (`clientErrTyOk_status`, `clientErrTyOk_intro`), stated so that the gate reads the type where `statusErrOk`'s
  `grpcErrMethodsOk` calls `Is` (the `∀ e, ⌜interface.mkOk T v = ok e⌝ → …` hypothesis is a type fact on `e`): at
  `*status.Error` its translated `Is`; at the other three, no `Is` (G-2: their method sets, from the classes the axioms
  take, have none).
- `closeErrOk err := clientErrTyOk err ∗ ⌜closeErrP err⌝` (was `statusErrOk err ∗ ⌜closeErrP err⌝`): equivalent, the same four
  laws; `ErrorsNewOk.lean`, the one proof that unfolded it, applies `closeErrOk_intro`.
- `RequestProgress_dist.spec`'s post: `clientErrTyOk err` (was `statusErrOk err`). Its one consumer
  (`isEtcdProgressNotifier_of_dist`) takes `statusErrOk` back with `clientErrTyOk_status`.

Measured (VM full run over the base `9f31a1bdbbc`; build, tcb with every collection, pin-check, gates): the three posts'
`Is` occurrences are now `*status.Error.Is` (translated, pinned) or decided absent (G-2), so the three `dyn … .Is` lines are
gone. Each is replaced by `dyn-cb … .Is`: the caller-supplied rep's own `Is` (`watchClientAt`/`watchUserAt` →
`isEtcdConn` → `grpcInvokerOk`'s error arm → `statusErrOk` → `grpcErrMethodsOk`, a flip pair), which the gate listed
under the `dyn` line before (a key with one direct occurrence is listed only as `dyn`). Net: 0 lines, 3 lines move from
`dyn` (a claim of the post) to `dyn-cb` (the precondition's, E's (i)); the baseline file gets the three `dyn-cb` lines by
hand (`--update` only removes), pending coordinator-E. `dyn … .Error` stays (the precondition's direct occurrence). tcb:
7 CHANGED (`Watch_dist`, `RequestProgress_dist`, `authd.WatchOn_dist`, and the four `authd.Lease_*On_dist`, whose
`leaseUserAt` reaches `closeErrOk`: text changed, meaning equivalent but for `RequestProgress_dist`'s post), no NEW, no
GONE.

## (i) The caller-supplied rows, left

**2026-12-16 (#94 pin428 G1, branch `p2-pin428-g1/2026-12-16`)**: the rep conjunct of each of the eight specs below
(`memberUpL`/`memberUpOnL`, `watchClientAt`, `watchUserAt`, `leaseUserAt`) is wrapped in `Perennial.callerSupplied`
(meaning unchanged), so G-8 reports these rows as `cs … via <def>` instead of `dyn`/`dyn-cb`; ledger of that date,
"dist reps marked callerSupplied". The lists below are the rows as they stood before.

**`RequestProgress_dist`** (42 rows):
- `dyn` from post statusErrOk (1): `.Is`
- `dyn` from post statusErrOk + watchClientAt (1): `.Error`
- `dyn` from watchClientAt (26): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from watchClientAt (14): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

**`Serve_dist`** (82 rows):
- `dyn` from memberUpOnL (27): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.Error` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from memberUpOnL (55): `.Apply` `.ApplyLeasePrimary` `.AuthDisable` `.AuthEnable` `.AuthInfoFromCtx` `.AuthStatus` `.Authenticate` `.Available` `.Checkpoint` `.Compaction` `.ConsistentIndex` `.Cost` `.DeleteRange` `.ForceSnapshot` `.Grant` `.Is` `.IsAdminPermitted` `.IsAuthEnabled` `.IsDeleteRangePermitted` `.IsPutPermitted` `.IsRangePermitted` `.Leader` `.LeaseClaimCurrent` `.LeaseGrant` `.LeaseRevoke` `.Lookup` `.MemberID` `.OnPreCommitUnsafe` `.Put` `.Range` `.Revision` `.Revoke` `.RoleAdd` `.RoleDelete` `.RoleGet` `.RoleGrantPermission` `.RoleList` `.RoleRevokePermission` `.String` `.Term` `.Txn` `.Unwrap` `.UserAdd` `.UserChangePassword` `.UserDelete` `.UserGet` `.UserGrantRole` `.UserList` `.UserRevokeRole` `.assign` `.disable` `.enable` `.genTokenPrefix` `.info` `.invalidateUser`

**`Watch_dist`** (42 rows):
- `dyn` from post watchStateElemP (1): `.Is`
- `dyn` from post watchStateElemP + watchClientAt (1): `.Error`
- `dyn` from watchClientAt (26): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from watchClientAt (14): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

**`authd.Lease_GrantOn_dist`** (42 rows):
- `dyn` from leaseUserAt (27): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.Error` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from leaseUserAt (15): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.Is` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

**`authd.Lease_LeasesOn_dist`** (42 rows):
- `dyn` from leaseUserAt (27): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.Error` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from leaseUserAt (15): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.Is` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

**`authd.Lease_RevokeOn_dist`** (42 rows):
- `dyn` from leaseUserAt (27): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.Error` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from leaseUserAt (15): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.Is` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

**`authd.Lease_TimeToLiveOn_dist`** (42 rows):
- `dyn` from leaseUserAt (27): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.Error` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from leaseUserAt (15): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.Is` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

**`authd.WatchOn_dist`** (42 rows):
- `dyn` from post watchStateElemP (1): `.Is`
- `dyn` from post watchStateElemP + watchUserAt (1): `.Error`
- `dyn` from watchUserAt (26): `.?` `.BatchTx` `.ConcurrentReadTx` `.Deadline` `.Do` `.Done` `.Err` `.ForceCommit` `.LockForSafeRangeDelete` `.LockInsideApply` `.LockOutsideApply` `.RLock` `.RUnlock` `.ReadTx` `.Size` `.SizeInUse` `.Unlock` `.UnlockForSafeRangeDelete` `.UnsafeCreateBucket` `.UnsafeDelete` `.UnsafeForEach` `.UnsafePut` `.UnsafeRange` `.UnsafeSeqPut` `.Value` `.cancel`
- `dyn-cb` from watchUserAt (14): `.Build` `.Close` `.CloseSend` `.Context` `.Get` `.GetRequestMetadata` `.OnPreCommitUnsafe` `.Put` `.RecvMsg` `.RequireTransportSecurity` `.ResolveNow` `.SendMsg` `.String` `.Unwrap`

