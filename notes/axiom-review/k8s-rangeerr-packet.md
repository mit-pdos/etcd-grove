# Packet: the view's `Range` error case (k8s dist GAP-1, future-revision half)

Session GAP1 (fkaashoek sessions, coordinator etcd-grove-03), 2026-11-28, branch
`gap1-rangeerr/2026-11-28` off `lean` @ `b56fd00d5d`. A request for a rule-#8 decision (a strengthened
trust-boundary claim: approval plus an independent `axiom`-skill review). **No Lean is changed**: this
packet only states the change, its evidence and the alternatives. The owner of the entry is the
dsverify-net track (#24, zeldovich-coordinator); the consumer is k8s dist (`notes/k8s-dist-k8-scope.md`,
"K8-23 plan", on `k8s-dist-k8/2026-11-28` @ `ed9322fe25`).

## 1. Where it is (file:line on `lean` @ `b56fd00d5d`)

| What | Where |
|---|---|
| The view's Range spec, error case `□ ∀ d, Ψe d` | `Proof/go_etcd_io/etcd/client/v3/KVService.lean:2456` (`etcdRangeSpecV`) |
| Its registration in the table (auth off) | `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/S2Interim.lean:93-94` (`etcdKvSvc`'s `/etcdserverpb.KV/Range` entry; `etcdSvc` at `:115` takes it before `etcdSvcRest`, the axiom at `:76`) |
| The axiom that claims the table is served | `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDist.lean:82` (`Serve_dist.wp_proof`; its docstring: "the member's handlers meet the view specs", through the conversions below) |
| The client side's registration of it | `KVService.lean:2543` (`kvRegsV`, Range at `etcdRangeSpecV`), `:2567` (`isKv`), from the view by `isKv_of_kvClientAt` (`.../etcd/dist/KVClientDist.lean:179`) |
| The in-process spec with the strong error case | `KVService.lean:578` (`etcdRangeSpecEW`), `:603` (`etcdRangeSpecE`), its error facts `rangeErrReply` `:559`; auth-mode form `KVServiceOn.lean:563` (`etcdRangeSpecMW`) |
| The view-to-member conversions (theorems) | `KVService.lean:2769` (`etcdRangeSpecV_E`), `KVServiceV.lean:130` (`etcdRangeSpecV_M`): today they discharge the member's two error arms with the view's `□ ∀ d, Ψe d` |
| What the future arm gives a linearizable read (theorem) | `Proof/go_etcd_io/etcd/client/v3/kubernetes/Defs.lean:253` (`rangeErrReply_future`: `rangeErrReply … (rangeFutureAt o) ⊢ ∃ σ, □ Q σ ∗ ⌜σ.rev < o.rev⌝` for `serializable = false`); `rangeFutureAt` is `Proof/go_etcd_io/etcd/server/v3/etcdserver/InvRead.lean:278` |
| What is owed | `rangeErrSound`, `kubernetes/Defs.lean:315`; owed by `K8sEtcd.Laws.get`/`.list`, `Proof/k8s_io/apiserver/pkg/storage/etcd3/EtcdClient.lean:103,123` (under `key ≠ [] ∧ K.live`); consumed by `store__getList.lean:144` (`readErrIs`, `ListDefs.lean:391`) and the checker's `listCommitOk` (`examples/k8s/etcd3/InvSteps.lean:1243`) |

## 2. The proposed change and its direction

Replace the view's error case `□ ∀ d, Ψe d` of `etcdRangeSpecV` (in place, or as a new `etcdRangeSpecVE`
registered by `etcdKvSvc` and `kvRegsV`; in place is simpler, since both users of `etcdRangeSpecV`, the
in-process `isKv` and `Serve_dist`, reach it through the same conversions) by:

```lean
def etcdRangeSpecV (γk : KVNames) : … :=
  fun _ (o : OpFull) Φ Ψe =>
    iprop((⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
      (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ → Ψe d) ∗
      ∃ Q : KVState → IProp GF, rangeUpdKV γk o Q ∗
        ((∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) -∗
          Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∗
        ∀ m : RangeRespM, rangeStOkV o Q m -∗ Φ m)
```

(the future arm in the same `∃ Q` scope as the success arm; with a serializable request `rangeUpdKV`
forces `Q = True`, so the arm says only that some state is below `o`, nothing linearized).

**Direction.** The spec is what the caller hands the server: the caller now owes `Ψe futureRevDesc` only
given a fired read update at a state below the revision asked (and every other description as before).
Callers get more; whoever *serves* the registration claims more: in process a theorem
(`etcdRangeSpecV_E`/`_M` re-proved: the future arm from `rangeErrReply_future`, moved down to a defs module
beside `rangeErrReply`; the serializable case from `rangeFutureAt` alone, `Q = True`), across machines the
axiom `Serve_dist` (rule #8). Its docstring's argument does not change: the member's handlers meet the
in-process `etcdRangeSpecM`/`E` (proved, error arms included), and the view spec converts to it; the only
cross-machine content is the one the success arm already claims, that the remote member fires the caller's
read update at the cluster's state (the KV names `kvCongr` to `Γ.kv`).

Not proposed here: the compacted half (`Ψe compactedDesc` owed only at a read above the compaction),
K8-5's dist half; same shape, same argument, and it can ride in the same review if #24 prefers one change.

Downstream (no axiom): `kv.Get.spec` over `isKv` carries the arm into its error post (the plan's
`KV_GetE_dist`, `k8s-dist-lean-plan.md` §2.2); the four `kubernetes.Client` re-proofs over `isKv`.

## 3. The Go evidence (etcd fork `upamanyus/etcd` @ `18ab647b0`, `etc/goose.py`'s etcd pin)

- **The only producer of the description on `KV/Range`.** `server/storage/mvcc/kvstore_txn.go:73-77`:
  `rangeKeys` returns `ErrFutureRev` iff `ro.Rev > curRev`, before the compaction check (`:81`), with
  `curRev` the read view's revision (the store's `currentRev` when the read txn began). `v3rpc/key.go:48-56`:
  `kvServer.Range` returns `togRPCError(err)`, which maps `mvcc.ErrFutureRev` to `rpctypes.ErrGRPCFutureRev`
  (`v3rpc/util.go:46`, `api/v3rpc/rpctypes/error.go:33`: `codes.OutOfRange`, "etcdserver: mvcc: required
  revision is a future revision" = `futureRevDesc`, `cache/v3/Base.lean:97`). The other producers of
  `ErrFutureRev` are other methods: `HashByRev` (`kvstore.go:181`, Maintenance `HashKV`), `updateCompactRev`
  (`kvstore.go:208`, `Compact`), `txn.checkRange` (`etcdserver/txn/range.go:179`, inside `Txn`), the
  corruption checker (`corrupt.go:610`), the client's watch (`client/v3/watch.go:133`) and the `cache`
  package (not in this deployment). None answers `KV/Range`.
- **Linearizable path.** `EtcdServer.Range` (`server/etcdserver/v3_server.go:139-145`): unless
  `r.Serializable`, `LinearizableReadNotify` first. `read/read.go:74-92`: the request waits on the current
  notifier; the loop swaps the notifier *before* `requestCurrentIndex` (`:111-117`), so the read index it
  waits for is confirmed by the leader after the request arrived, then waits until `appliedIndex ≥
  confirmedIndex` (`:133-137`) before releasing it. So the member's `currentRev` at the read is at least
  the cluster's revision at some point after the request started, and at most the cluster's current one
  (applied ≤ committed): the read's state is the cluster's state at a point inside the request's window.
  `rev > curRev` there means the cluster was below `rev` at that point: the proposed arm.
- **Serializable reads: the risk, and k8s does not send them.** With `r.Serializable` there is no read
  index: a lagging member (partitioned, restarting) answers `ErrFutureRev` for a revision the cluster
  committed long ago (shown by the test below). The proposed arm is sound there only because
  `rangeUpdKV` forces `Q = True` for a serializable request. k8s's client never sends one:
  `client/v3/kubernetes/client.go`, `Get` is `KV.Get(ctx, key, WithRev(opts.Revision), WithLimit(1))` and
  `List` is `KV.Get(ctx, rangeStart, WithRange(..), WithLimit(..), WithRev(..))`, no `WithSerializable`
  (also in the verified translation: the client's request carries `serializable = false`, which the
  in-process `rangeErrReply_future` already needs).
- **Compaction.** `rangeKeys` checks the future case first; a compaction only moves `compactMainRev`, never
  `currentRev`, so it cannot make a committed revision look future.
- **The client's retries.** `isSafeRetryImmutableRPC` (`client/v3/retry.go:54-73`) stops on any
  `EtcdError` whose code is not `Unavailable`; `ErrGRPCFutureRev` is `OutOfRange`, so the client returns
  it from the attempt that got it, and each attempt (possibly at another endpoint after `Unavailable`) is
  its own linearizable read. `rpctypes.Error` turns a status into `ErrFutureRev` by its message only, so
  only a server status with that exact message gives the description.
- **Restarts and leader changes.** A restarted member's read index still comes from the current leader
  (`requestCurrentIndex`), and it waits to apply up to it; a leader change fails the read
  (`ErrLeaderChanged`, other description), it does not answer with a stale revision.

## 4. The test (`examples/axiomcx/rangefuturerev/rangefuturerev_test.go`)

Run against a real 3-member cluster (etcd's integration framework, as `axiomcx/n5item1`), at the pin, Go
1.27.3; how to run it is in the file's header. It refutes the arm if a linearizable k8s read at a revision
already committed before the request started (a `Put` had returned it) fails with `ErrFutureRev`.

Run 2026-11-28 (`go test -tags rangefuturerev ./integration/rangefuturerev -count=1 -v`,
`RFR_STRESS_SECONDS=90`), both tests pass; the arm **survives**:

- `TestLaggingFollower` (a follower partitioned from both peers, 20 puts through the leader, committed
  revision 22): serializable `Get` rev 22 on the follower → `ErrFutureRev` (the control: the risk is real for
  serializable reads); k8s's `Client.Get` and `Client.List` rev 22 there → `context deadline exceeded` (3 s;
  the read index cannot be confirmed), never the future error; after healing, `Get` rev 22 → ok, header 22.
- `TestStress` (90 s; a writer; 7 readers, two per member and one on all endpoints; a nemesis that
  partitioned a follower 37 times, stopped and restarted a member 33 times, the leader about half of them,
  and compacted 36 times; final revision 13451): k8s `Get`/`List` at committed revisions: 488118 ok, **0
  future-revision errors**, 7 compacted, 4 other; the serializable control at the same revisions: 84
  future-revision errors (243706 ok); the positive control (k8s `Get` a million revisions ahead): 244016
  future-revision errors, 9 other.

Not tried: lease-based read index (raft's `ReadOnlyLeaseBased`, which trusts clocks: etcd's server never
sets raft's `ReadOnlyOption`, so it runs raft's default `ReadOnlySafe`, a quorum round per read index), learners (the deployment has none: `Serve_dist`'s docstring),
the gRPC proxy (not in the deployment).

## 5. Who consumes it

k8s dist (`K8-23`): the dist `K` of `newKubeClient` (`live := True`, forced by `Serve.spec`'s `c.K.live`);
its `get`/`list` laws owe `rangeErrSound` (`EtcdClient.lean:103,123`), which today only the in-process
`K` (`inProcEtcd`) can give. Through them: `NewStoreOnly` on the dist `K`, `store.getList`'s `readErrIs`
(a future-revision error becomes apiserver's `TooLargeResourceVersion`, `ETooLarge`), and the checker's
model (`examples/k8s/etcd3/k8setcd3.go:571`, `export.go:379`: an `ETooLarge` answer commits at a state
below the asked revision, `listCommitOk`). Nothing else reads the view's Range error case today.

## 6. Alternatives

1. **k8s treats a future-revision error like any other error** (drop `rangeErrSound` from the dist laws,
   or keep it only under an in-process flag). Cost: `store.getList`'s `ETooLarge` answer has no
   linearization point, so the k8s model must accept `ETooLarge` unconstrained (as `EOther`: "may or may not
   have happened", with no state) in the dist statement. The checker would then not catch an apiserver or
   etcd bug that answers "too large resource version" for a revision already reached, a bug class k8s has
   had (stale serializable/cached reads answering TooLarge); and the dist statement would differ from the
   in-process one in its model, a second checker to audit. No axiom change.
2. **A separate `etcdRangeSpecVE` registered only by `etcdKvSvc`** (the K8-23 plan's wording), keeping
   `etcdRangeSpecV` for the in-process `isKv`: the same claim for `Serve_dist`, but two Range view specs
   and two `isKv` forms; no reason found to prefer it.
3. **Wait for #24's S2** (`grpcServes (etcdSvc Γ mid)` proved from the handlers' contracts): then the
   strengthened entry is proved, not claimed; k8s dist `K` waits until then.
4. **Prove it now from `etcdRangeSpecE`** without touching `Serve_dist`: not possible: the table's entry is
   what `Serve_dist` serves, and the view spec is the only Range spec a remote client holds.

Recommended: the change of §2 (in place), with the compacted half if #24 wants one review for both.
