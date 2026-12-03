<!-- Fresh review (helper r19, 2026-12-03) of grpc-appendmd @ a71b714102: rawMDAt's row bound (producers withVersion, WithRequireLeader via NewOutgoingContext), AppendToOutgoingContext's innerCancelCtx spec, [HasExt reflectExt] binders. Experiments in /shared/tmp/zeldovich-proving-3/grpc/r19/. -->
# r19 review: `metadata.rawMDAt` gains `rows.length < maxAddr` (grpc-appendmd/2026-12-03)

Reviewed at `grpc-appendmd/2026-12-03` HEAD `a71b714102` (snapshot `git archive` in `r19/snap/`), Perennial pin
`8ca9f0245`, grpc-go v1.84.0 (`/root/go/pkg/mod/google.golang.org/grpc@v1.84.0`), etcd `d60ae0595`
(`.lake/go-src/etcd`). Read-only: no repository file or branch touched, no Lean run.

**Verdict: SOUND** (with two informational notes that are not about this change).

## 1. Axioms whose statements reach `rawMDAt`

How found: a transitive closure over the `def`/`abbrev` bodies, from `metadata.rawMDAt`
(`r19/scripts/closure4.py`, output `r19/closure.txt`). The chain is `rawMDAt` -> `builtRawMDRaw` ->
`outgoingHeld` -> {`outMD`, `outgoingCtxOk`} -> {`outgoingCtxOkC`, `libCtxOk`, `libCtxOkC`} -> the specs and
invariants built on them. Name matches on short unqualified names (`members`, `memberAt`, `New.spec`) gave
false hits. I removed those by hand (`reflect.New`, bridge `New`, `rand_ax`; and in the looser run
`closure5.txt`, the `membership.*`/`schema.*`/`NewClient` chains through `members`). Names below are as in
`etc/tcb-baseline.txt`. All are still axioms on the branch.

| Axiom | Where `rawMDAt` occurs | Kind |
|---|---|---|
| `withVersion.wp_proof` (`Proof/go_etcd_io/etcd/client/v3/withVersion.lean:27`) | pre `outMD ctx md` (negative); post `outMD ci (mdSet …)` (positive) | **producer** (new `rawMD`) |
| `WithRequireLeader.wp_proof` (`…/client/v3/WithRequireLeader.lean:34`) | post `outgoingCtxOkC c`; the `WithCancel` triple's `libCtxOk ctx'`, `outgoingCtxOkC ctx'` (positive) | **producer** |
| `context.WithCancelValCtx.wp_proof` (`Proof/context/WithCancelValCtx.lean:38`) | pre `outMD inctx md`, post `outMD ctx' md` (the same value at the key) | passes the value on |
| `traceutil.Tracer.Start.wp_proof` | post `libCtxOk ctx -∗ libCtxOk ctx'` | passes on |
| `tracing.Start.wp_proof` (k8s) | `k8sCtxOk ci` in the pre, `k8sCtxOk ci'` in the post | passes on |
| `streamKeyFromCtx.wp_proof` | pre `outMD ctx md` only | consumer |
| `grpc.ClientConn.Invoke.wp_proof`, `grpc.ClientConn.NewStream.wp_proof` | `grpcInvokerOk`/`grpcStreamerOk` (`outMD` of the call context, given to interceptor contracts) | consumer / passes on |
| `grpc.Server.Serve.wp_proof`, `grpc_prometheus.ServerMetrics.{Stream,Unary}ServerInterceptor.wp_proof` | `libCtxOk`/`libCtxOkC` of handler/stream contexts (`isServerReadM`, `srvRawStreamIs`, `grpcRunCtx`) | passes on (server contexts) |
| `EtcdServer.{rangeStream,leaseTimeToLive,monitorClusterVersions,monitorStorageVersion}.wp_proof`, `etcd_noOtherRefusal` | through `isServerReadM`/`isServerReqM` -> `isReqAuthBound` -> `libCtxOk` | consumer / passes on |
| `etcd_dist.*_dist.wp_proof` (`KV_{Put,Get,Delete}On`, `Txn_CommitOn`, `Lease_{Grant,Revoke,Leases,TimeToLive}On`, `Watch`, `WatchOn`, `RequestProgress`, `Auth_{UserAdd,UserGrantRole,RoleAdd,RoleGrantPermission,AuthEnable}`, `NewServer`, `PeerServe`, `NewPeerHandler`), `New_user_dist`, `Client_Lease*_dist`, `Lease_Grant*_dist`, `st_dist`/`st_on_dist` | `outMD ctx md` of the caller's context in the pre; server facts through `isServerReqM` | consumer / passes on |

`NewOutgoingContext` has no spec or axiom of its own. It appears only inside the two producers.
`context.WithTimeoutBackgroundMd.wp_proof` is a theorem (`Proof/context/WithTimeoutBackgroundMd.lean:30`),
and `metadata.AppendToOutgoingContext.wp_proof` is now a theorem (removed from `etc/tcb-baseline.txt`).

### Why every positive occurrence stays true

In a negative position the bound only makes the axiom weaker. In a positive position, the claim
`rawMDAt v M rows` already said, before the change, that `v` is a real `rawMD` whose `added` field is a
slice holding `rsl`, with `rsl.length = rows.length`. In a real Go run, such a slice has
`len ≤ maxAlloc / 24 = 2^48/24 ≈ 1.17·10^13 < 2^47 = maxAddr`: the element is a 24-byte `[]string`, and
`makeslice` refuses anything larger. So the new conjunct follows, in Go, from what every producer already
claimed. No axiom that was true before becomes false.

The producers themselves, checked against the code:

- etcd `client/v3/ctx.go:28-38` (`WithRequireLeader`) and `:41-51` (`withVersion`): both branches return
  `metadata.NewOutgoingContext(ctx, md)`.
- grpc v1.84.0 `metadata/metadata.go:243-245`: `NewOutgoingContext` is
  `context.WithValue(ctx, mdOutgoingKey{}, rawMD{md: md})`. `added` is nil, so `rows = []` and
  `0 < 2^47`.
- `context.WithCancelValCtx` hands on the parent's value, so the bound comes from its own pre.
- The only other place that builds a `rawMD` is `metadata.go:250-262` (`AppendToOutgoingContext`), which
  makes `added` with `make([][]string, len(md.added)+1)`. That function is now proved: the bound on the new
  slice comes from ownership (`ownSlice_length_lt_maxAddr_of_cells`, proof line ~270).

**Attempted counterexample** (`r19/gox/rows_test.go`, `go test` passes, go1.26.0 linux/amd64):

- `TestRowsCount`: a context's `rawMD` row count is the number of `AppendToOutgoingContext` calls since
  the last `NewOutgoingContext`. Five appends give 5 rows, `NewOutgoingContext` resets to 0, one more
  append gives 1.
- `TestMakeRowsAtBound`: `make([][]string, 1<<47-1)` panics with `runtime error: makeslice: len out of range`.

So no Go program can hold a `rawMD` with `2^47` rows. The bound is false only for a value forged with
`unsafe`, which Goose cannot translate.

One side observation, not new and not about the bound: a user-defined `Context` whose `Value(k)` records
`k` can capture `mdOutgoingKey{}` (the test's `spy` does exactly that). It can then `WithValue` a
real `rawMD` taken from another context under that key. Even then the stored value is a real `rawMD`, so
its row count stays below the limit.

## 2. `AppendToOutgoingContext`'s new spec

- **Not an axiom any more.** The spec is proved over the translated body (`Code/…/metadata.toml` adds
  `AppendToOutgoingContext` to `translate`). Its post is trusted only through the translation and the
  callee specs: Perennial `context.wp_WithValue` (needs `[HasExt reflectExt]`), `strings.ToLower`, and
  `atomic.Value.Load`. Since it is now proved, the change cannot make it unsound.
- **Post is true in Go.** A `*valueCtx`'s `value(…, &cancelCtxKey)` walks to its parent, so the new
  context's innermost `*cancelCtx` is the parent's (`innerCancelCtx ci cd`). The other conjuncts are the
  old ones.
- **Every real caller meets the premise `innerCancelCtx ctx cd`:**

  | Caller | Context | Lean fact |
  |---|---|---|
  | `examples/lib/authwork/authwork.go:78-80`, `:193-195` | `WithTimeout(Background())` | `client.wp_WithTimeout_bgMdI` |
  | `examples/etcd/authlease/authlease.go:111-113` | `WithTimeout(Background())` | `client.wp_WithTimeout_bgMdI` |
  | `examples/etcd/dist/client/authlease.go:28-30` | `WithTimeout(Background())` | `client.wp_WithTimeout_bgMdI` |
  | `examples/lib/grpcdriver/grpcdriver.go:244-248` | `WithCancel(Background())`, then chained appends | `innerCancelCtx_cancelCtx`, then the previous post (`meta_.lean` loop invariant) |

  `examples/specreq/clientv3client/auth.go:107` has no Lean proof.
- **Caveat (completeness only):** the premise rules out a context with no `*cancelCtx` below it, for example
  `AppendToOutgoingContext(context.Background(), …)` or k8s's `channelContext`. Go accepts those, but the
  spec cannot be applied to them. This weakens the spec; it does not make it unsound. Nothing proved today
  makes such a call.

## 3. `[HasExt reflectExt]` additions

The branch changes no `TopLevelRobustness`, `TopLevelDefs` or `Adequacy*` file (`git diff lean...HEAD --stat`).

- The theorems that gained the binder are `wp_reqCtx`, `metadata.wp_AppendToOutgoingContext`
  (`authwork/Link.lean:210`), `etcd_authlease.wp_reqCtx` (`MainLinked.lean:74`), `wp_Work_dist`
  (`PrincipalsLinked.lean:105`), `wp_reqCtxD` (`RunAuthLeaseLinked.lean:66`) and `authkv_reqCtx`
  (`auth/Results.lean:106`).
- Their users already took `[HasExt reflectExt]`: `wp_principalOp`, `wp_RunAuthLease`,
  `etcd_authlease.wp_noAuth`/`wp_absent`/`wp_foreign`, authwork's `wp_Work`, and grpcdriver's `wp_meta`.
- The closed theorems instantiate concrete extension bundles that include `reflectExt` (for example
  `etcdNetExts`, `Robustness.goExts`), so the instance is supplied there.

No top-level statement changes. `authkv_reqCtx` is an exported, non-closed result whose statement gained a
hypothesis that every deployment discharges.

## Informational (pre-existing, not this change)

Perennial's `wp_slice_make2` (`Perennial/Golang/Theory/Slice.lean:870`) asks only `0 ≤ len`. Go's
`makeslice` panics once `len·elemsize > maxAlloc` (the `TestMakeRowsAtBound` output above). Perennial's
README (line ~192, `growslice`) and `notes/perennial-changes.md:1122` (append) record the same gap. It would
matter here only if a `rawMD` could have about `1.17·10^13` rows, which needs a 256 TiB slice; no
counterexample exists.

## Files

- `/shared/tmp/zeldovich-proving-3/grpc/r19/review.md` (this report)
- `/shared/tmp/zeldovich-proving-3/grpc/r19/gox/rows_test.go` (the Go tests)
- `/shared/tmp/zeldovich-proving-3/grpc/r19/closure.txt`, `closure5.txt`, `scripts/` (the axiom closure)
