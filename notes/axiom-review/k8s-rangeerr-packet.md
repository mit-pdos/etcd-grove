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

## 7. The compacted half (K8-5), and the Lean text (session GAP1b, 2026-11-28)

coordinator-E's approval (#50, 18:39:19Z) covers the future half, conditional on the #24 `axiom` review; the
compacted half rides in the same review with its own Go evidence (below). The Lean text is on this branch
(`KVService.lean`, `etcdRangeSpecV`; §7.4 lists where it differs from §2, as asks).

### 7.1 What k8s needs, and what the view says today

- **Need** (`notes/k8s-dist-k8-scope.md` on `k8s-dist-k8/2026-11-28`, row K8-5): `IsResourceExpired e →` the
  etcd range was at `withRev > 0`, so `compacted(raw) → PastRead ∨ PinnedRead`. Nothing in `lean`'s k8s cone
  states it yet: `k8s.rangeErrSound` (`kubernetes/Defs.lean`) is the future half only (B4), and `kvGetFuture.law`
  (`kubernetes/KvDefs.lean` on that branch @ `ec580c7cd3`) carries only `rangeErrSound`. K8-5's dist half was
  already marked blocked on **D2** (`crev ≤ cur`).
- **Today**: the view's error case is `□ ∀ d, Ψe d`: nothing about `compactedDesc`. In process,
  `etcdRangeSpecEW`/`MW` give `rangeErrReply … (rangeCompactedAt o)`: a log `l` read after the read index
  (linearizable), the update `□ Q (kvStateOf l lt)` fired there, `o.rev ≤ len l - 1` and
  `rangeRev(len l - 1, o.rev) < crev` with `-1 ≤ crev` and `E.Cp crev`. **It does not give `crev ≤ len l - 1`**,
  so not `0 < o.rev`: positivity needs D2 in process (§7.4).

### 7.2 The Go (fork `upamanyus/etcd` @ `18ab647b0`)

- **Only producer on `KV/Range`**: `rangeKeys` (`server/storage/mvcc/kvstore_txn.go:73-83`): future check first
  (`ro.Rev > curRev`); then `rev <= 0 → rev = curRev`; then `rev < tr.s.compactMainRev → ErrCompacted`. So a
  compacted answer has `ro.Rev ≤ curRev`, and, for `ro.Rev ≤ 0`, `curRev < compactMainRev`. `v3rpc/util.go:45`
  maps it to `ErrGRPCCompacted` (`OutOfRange`, "etcdserver: mvcc: required revision has been compacted" =
  `compactedDesc`, `cache/v3/Base.lean:99`); not retried (`retry.go:54-73`, only `Unavailable`). Other producers
  are other methods (`HashKV` `kvstore.go:178`, `Compact` `kvstore.go:204`, `Txn`'s `checkRange`
  `txn/range.go:181`, the corruption checker, the gRPC proxy's cache, watch cancel reasons).
- **`compactMainRev ≤ curRev`, so never at revision 0** (D2 in Go): `store.Read` takes `s.mu.RLock` and holds it
  until `End` (`kvstore_txn.go:47-63,161-164`); `Compact` takes `s.mu.Lock` around `updateCompactRev`
  (`kvstore.go:272-281`), which refuses `rev > currentRev` (`:206`) before setting `compactMainRev`
  (`:211`): so during a read `compactMainRev` is fixed and at most the `currentRev` it was set under, which is at
  most the read's `curRev`. `restore` (`kvstore.go:367-385`, under `Restore`'s `s.mu.Lock`) raises
  `currentRev` to `compactMainRev` and to the scheduled compaction. A snapshot install restores the same way.
- **Linearizable vs serializable**: the read state's `curRev` is, for a linearizable read, the cluster's revision
  at a point of the request's window (§3), so the arm `o.rev ≤ σ.rev` at a fired update holds; for a serializable
  read `Q = True` (`rangeUpdKV`) and only the existence of some state at or above `o.rev` is claimed (true:
  `curRev` is a revision the cluster has reached). Positivity holds for both (it is local to the member).
- **A compaction racing the read**: excluded by `s.mu` (above); a compaction applied before the read is seen whole,
  one after is not seen at all.

### 7.3 The test (`examples/axiomcx/rangefuturerev/rangecompacted_test.go`, `TestCompactedStress`)

3-member cluster at the pin, Go 1.27.3, run like `rangefuturerev_test.go` (both files copied). A writer; a
compactor at the **latest committed revision** every 1-4 ms; readers on every member; a nemesis partitioning a
follower and restarting members (the leader half the time; a restart restores `compactMainRev`). Run
2026-11-28, `RFR_STRESS_SECONDS=90`, **PASS**: final revision 7522, 2091 compactions (834 refused as already
compacted), 37 partitions, 39 restarts.

| Reads | ok | future | compacted | other |
|---|---|---|---|---|
| k8s `Get`/`List` at revision 0 (linearizable) | 366550 | 0 | **0** | 15 |
| serializable `Get` at revision 0 | 183647 | 0 | **0** | 7 |
| k8s `Get` 1-3 above the committed revision (racing) | 12916 | 171329 | 10 (all with the cluster at or above the revision after the error: **0 refuted**) | 7 |
| positive control: k8s `Get` at a committed revision | 125857 | 0 | 57886 | 9 |

### 7.4 The Lean text, and its asks to coordinator-E (superseded by §7.5)

On `gap1-compacted/2026-11-28` (was this branch before §7.5), `etcdRangeSpecV` (`Proof/go_etcd_io/etcd/client/v3/KVService.lean`, docstring with the Go
citations):

```lean
    iprop((⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
      (□ ∀ d, ⌜d ≠ futureRevDesc ∧ d ≠ compactedDesc⌝ → Ψe d) ∗
      ∃ Q : KVState → IProp GF, rangeUpdKV γk o Q ∗
        (((∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) -∗ Ψe futureRevDesc) ∧
          ((∃ σ : KVState, □ Q σ ∗ ⌜sint.Z o.base.rev ≤ (σ.rev : Int)⌝) -∗ Ψe compactedDesc)) ∗
        ∀ m : RangeRespM, rangeStOkV o Q m -∗ Φ m)
```

In process: `rangeErrReply_futureV`/`rangeErrReply_compactedV` (`KVService.lean`, beside `rangeErrReply`, taking
`Q = True ∨ linearizable`), used by `etcdRangeSpecV_E` and `etcdRangeSpecV_M` (`KVServiceV.lean`);
`kubernetes.rangeErrReply_future` is now their linearizable case (same statement). `Serve_dist`'s docstring
gains a paragraph on the Range arms.

**Ask A1 (compacted arm without positivity).** The arm is `o.rev ≤ σ.rev`, not `0 < o.rev ∧ o.rev ≤ σ.rev`:
positivity (K8-5's actual need) is D2, which the in-process facts do not give (`rangeErrReply` has
`-1 ≤ crev`, not `crev ≤ len l - 1`), so `etcdRangeSpecV_E`/`_M` could not be re-proved with it. Getting it means
threading `crev ≤ rev` from mvcc's read (`store.Read`'s docstring says `crev` is "a revision of `log` (or -1)";
`MvccReachable`'s `compact` step keeps `crev ≤ rev`) through `EtcdServer__Range`'s `hlL`, `rangeErrAt`
(`ReadOn.lean`) and `rangeErrReply`: a server-read change, not this session's. Proposed: the review covers both
forms (the Go evidence of §7.2-7.3 is for positivity too), this branch lands the weak form, and positivity follows
as a theorem-side change plus adding `0 < sint.Z o.base.rev ∧` to the arm under the same review verdict. The weak
arm alone does not unblock K8-5.

**Ask A2 (`∧`, not `∗`, between the error arms).** §2 put the future arm in `∗` with the success arm; with two
error arms they are `∧` (as `etcdRangeSpecEW`/`MW`): the caller gives one resource for whichever error comes. The
server's claim is only that it answers one error at most once, which `Serve_dist` already relies on for success
vs error.

**K8-24 (`kvGetFuture.law`, owned `Kvs`)**: no conflict. The law's owned reply is the success arm's
(`rangeRespMsgO`, from `kv.Do.spec`); the change touches only the error arms, and the law's error arm (under
`rangeCheck = none ∧ linearizable`) is what the future arm gives.

### 7.5 Decision (coordinator-E, #50 18:56:49Z) and where things are

The review (#24 18:54:09Z, `notes/axiom-review/k8s-rangeerr-review.md`, merged here): future half **SOUND**;
compacted half **SOUND WITH CONDITIONS** (its form C1: `∃ σ crev, □ Q σ ∗ ⌜crev ≤ σ.rev ∧ o.rev ≤ σ.rev ∧
rangeRev(σ.rev, o.rev) < crev⌝`, i.e. `0 < o.rev ∧ o.rev < σ.rev`; never over `σ.compacted`). Decided:

- **This branch lands the future half only**, `etcdRangeSpecV` exactly the reviewed text (review §"Future half",
  lines 27-32): the other-descriptions arm excludes `futureRevDesc` only, the future arm in `∗` with the success
  arm. In process: `rangeErrReply_futureV` (`KVService.lean`, beside `rangeErrReply`), `etcdRangeSpecV_E`/`_M`
  give the members' compacted arm from the other-descriptions arm (`compactedDesc_ne_futureRevDesc`);
  `kubernetes.rangeErrReply_future` keeps its own proof (unchanged). Asks A1-A2 lapse with it.
- **The compacted half lands separately**, on `gap1-compacted/2026-11-28` (@ `a80cff0857`, pushed; NOT queued).
  Its state: Lean with the arm `o.rev ≤ σ.rev` (A1's weak form, not C1), `∧` between the arms,
  `rangeErrReply_compactedV`, and the Go test `rangecompacted_test.go` (§7.3). Not built (its build was
  cancelled before it started). Left, in order: (a) the arm in C1's form (non-strict `crev ≤ σ.rev`, `crev`
  existential, not `σ.compacted`); (b) `crev ≤ log.length - 1` proved in process from mvcc's read spec
  (`store.Read`'s "a revision of `log` (or -1)", through `EtcdServer__Range`'s `hlL`, `rangeErrAt`,
  `rangeErrReply`) so `etcdRangeSpecV_E`/`_M` re-prove; a trusted mvcc spec change, if needed, goes to
  coordinator-E first; (c) a short re-review of that exact text.
  Note for `gap1-compacted`: its `rangeErrReply_{future,compacted}V` need `(by simp [hs])` in the serializable
  case, and its `kubernetes/Defs.lean` wrapper fails (`client.Assumptions` not in scope there): keep the
  original proof, as this branch does.

### 7.6 Handoff (GAP1b, 2026-11-28, context limit)

Done: future half as reviewed, at `baa90c38c9`; the review merged; KVService cone built on fk-lean2 (38 leaves,
EXIT 0, worktree `wt/gap1-rangeerr/2026-11-28`); vocabulary diff (no statement change; `/shared/tmp/gap1b/delta/premdiff.txt`);
queue draft `/shared/tmp/gap1b/queue.md` (review link and approval in). Left: `etc/tcb-report.py --check` on fk-lean2
(queued behind row3-integ's full build, `/shared/tmp/gap1b/tcb.log`; may need a full `lake build` of the
worktree first, since only the cone was built), then fill the draft's TCB line. Compacted half: §7.5.

### 7.7 The compacted half in form C1 (session GAP1-C, 2026-11-30, branch `gap1-compacted-c1/2026-11-30`)

Approved by coordinator-E (#50 2026-11-30 00:34Z) to land on its own, under conditions: D2 proved in process
first; a fresh `axiom`-skill re-review of the exact final text; the land post states the direction and the
top-level theorems over `Serve_dist.wp_proof`; full gates. This section is the text to review.

**D2, proved (no new trust).** `crev ≤ log.length - 1` at a failed range, from mvcc's API: `txn.reach_crev`
(`txn/ApiLemmas.lean:36`, a theorem over `MvccReachable`: `-1 ≤ σ.crev ∧ σ.crev ≤ σ.rev`; the `compact` step
needs `r ≤ σ.rev`, Go's `updateCompactRev` refusing `rev > currentRev`), at the state `σ` whose log
`EtcdServer.Range`'s read returns (`srvApi.kvReadAtG`'s `Hσ`). Threaded, as a new pure conjunct
`crev ≤ (log.length : Int) - 1` after `-1 ≤ crev`, through: the dispatch post in
`EtcdServer__Range.lean` (both modes, `range_tail` and the auth-on `hDS`), `hlL` and
`rangeErrOut_of_result`'s `hl`; `rangeErrAt` (`ReadOn.lean`, defs: the server spec's vocabulary, a stronger
post); `rangeErrReply` (`KVService.lean`, defs: the in-process member specs' error facts, the caller's
premise, so callers get more). No mvcc spec changes; no axiom touches `rangeErrAt`/`rangeErrReply`.

**C1, before** (`lean` @ `035831ea2e`, `etcdRangeSpecV`, `Proof/go_etcd_io/etcd/client/v3/KVService.lean`):

```lean
    iprop((⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
      (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ → Ψe d) ∗
      ∃ Q : KVState → IProp GF, rangeUpdKV γk o Q ∗
        ((∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) -∗
          Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∗
        ∀ m : RangeRespM, rangeStOkV o Q m -∗ Φ m)
```

**C1, after** (the review's C1 text, `notes/axiom-review/k8s-rangeerr-review.md` §"Compacted half"):

```lean
    iprop((⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
      (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ →
        ⌜d ≠ go_etcd_io.etcd.cache.v3.compactedDesc⌝ → Ψe d) ∗
      ∃ Q : KVState → IProp GF, rangeUpdKV γk o Q ∗
        (((∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) -∗
            Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∧
          ((∃ (σ : KVState) (crev : Int), □ Q σ ∗
              ⌜crev ≤ (σ.rev : Int) ∧ sint.Z o.base.rev ≤ (σ.rev : Int) ∧
                sint.Z (mvcc.rangeRev (W64 (σ.rev : Int)) o.base.rev) < crev⌝) -∗
            Ψe go_etcd_io.etcd.cache.v3.compactedDesc)) ∗
        ∀ m : RangeRespM, rangeStOkV o Q m -∗ Φ m)
```

Three changes: the other-descriptions arm also excludes `compactedDesc`; the compacted arm (C1: non-strict
`crev ≤ σ.rev`, `crev` existential, never `σ.compacted`); the future arm and the compacted arm joined by `∧`
(alternatives, as `etcdRangeSpecEW`/`MW`), where the future arm was in `∗` with the success arm. No
precondition: the arm has no premise of its own beyond the caller's `Q` (`rangeUpdKV`).

**Direction: the axiom claims more.** The spec is what the caller hands the server: the caller now owes
`Ψe compactedDesc` only given a fired read update at a state `σ` and a `crev ≤ σ.rev` with
`o.rev ≤ σ.rev` and `rangeRev(σ.rev, o.rev) < crev` (equivalently `0 < o.rev < σ.rev` for some fired `σ`),
where before it owed it unconditionally; and it owes one resource for both error arms (`∧`), where the future
arm was separate (`∗`). Callers get more; `Serve_dist.wp_proof` (`ServeDist.lean`, the cross-machine member
claim) claims more: that the remote member answers `ErrCompacted` on `KV/Range` only after such a read. In
process the claim is proved: `rangeErrReply_compactedV` (`KVService.lean`, beside `rangeErrReply_futureV`, from
D2 and `rangeCompactedAt_kvState`), used by `etcdRangeSpecV_E` and `etcdRangeSpecV_M` (`KVServiceV.lean`).
`Serve_dist`'s docstring gains a paragraph on the compacted half; its statement text is unchanged (it names
`etcdRangeSpecV`, whose body changes).

**Go paths that answer `ErrCompacted` on `KV/Range`** (fork @ `18ab647b0`; for the re-review): only
`rangeKeys` (`kvstore_txn.go:73-83`), after the future check, at `rangeRev(curRev, ro.Rev) < compactMainRev`;
`compactMainRev ≤ curRev` during the read (`s.mu` shared from `Read` to `End`; `Compact` under `s.mu.Lock`, after
`updateCompactRev` refused `rev > currentRev`; `restore` raises `currentRev`). A compaction racing the read: before
`Read`'s snapshot it is seen whole (`crev ≤ curRev`), after it not at all. A pinned or past revision
(`0 < ro.Rev < compactMainRev ≤ curRev`): the arm's premise holds at `σ` the state read, `crev` the compaction
revision. Revision `≤ 0`: reads at `curRev ≥ compactMainRev`, never compacted (§7.3: 0 in 550,197 such reads).
Go test: `examples/axiomcx/rangefuturerev/rangecompacted_test.go` (`TestCompactedStress`, §7.3), restored on this
branch from `63b69b3165` (lean's merge of `gap1-compacted` had dropped it).

**Downstream** (no statement change): the callers' preconditions `rangePre_V` (`KVService.lean`) and
`kubernetes.rangePre_VF` (`KvGetFuture.lean`, the compacted arm discharged by `compactedDesc_ne_futureRevDesc`)
re-proved; `kubernetes.rangeErrReply_future` and `rangeErrReply_futureV` take the new conjunct.

### 7.8 START HERE (GAP1-C handoff, 2026-11-30, context limit)

- Branch `gap1-compacted-c1/2026-11-30` (worktree `/shared/etcd-grove-gap1c`, Perennial f5be43244, manifest
  `/shared/tmp/manifest-f5be.json`). All Lean of D2, C1 and the downstream re-proofs is written (§7.7 lists it);
  the C1 before/after text and the direction are in §7.7; the land-request draft is `/shared/tmp/gap1c/queue.md`.
- Build: the 43 library leaves of `ReadOn.lean`/`KVService.lean` (`/shared/tmp/gap1c/leaves-all.txt`), log
  `/shared/tmp/gap1c/b2.log`. If it was not green when the session ended, the uncommitted work is the patch
  `/shared/tmp/gap1c/wip.patch` (apply with `git apply`): fix the first error (`etc/lean-check.py
  --packages=/shared/tmp/manifest-f5be.json FILE`), rebuild the leaves, commit.
- Touched: `EtcdServer__Range.lean` (D2 conjunct, `refine … rotate_left`), `ReadOn.lean` (`rangeErrAt`),
  `KVService.lean` (`rangeErrReply`, `rangeCompactedAt_kvState`, `rangeErrReply_compactedV`, `etcdRangeSpecV`,
  `etcdRangeSpecV_E`, `rangePre_V`), `KVServiceV.lean` (`etcdRangeSpecV_M`), `kubernetes/Defs.lean`,
  `kubernetes/KvGetFuture.lean` (`rangePre_VF`), `ServeDist.lean` (docstring only), the Go test restored.
- Next: green build; the coordinator arranges the fresh `axiom`-skill re-review of §7.7's text; fill the draft's
  FILL lines (k8s roots from `etc/tcb-report.py --roots`); full gates; land-queue.

### 7.9 Re-review of form C1 (2026-11-30) and what followed (agent GAP1-D)

**Verdict: SOUND WITH FIXES** (fresh `axiom`-skill reviewer for etcd-grove-03, read-only, of `344970351a`;
report `/shared/tmp/gap1c-review/review.md`, Go tests `/shared/tmp/gap1c-review/boundary_test.go`, output
`test-output.txt` there). Every Go path answering `ErrCompacted` on `KV/Range` (only `rangeKeys`, under `s.mu`,
`compactMainRev ≤ curRev`: revision 0, pinned revisions, racing compactions, serializable reads, lagging
followers, pagination, restore after a tombstone) lies inside the arm; the arm is precondition-free; the `∧` of
the two error arms is sound (one error per call). Its Go tests: `TestBoundary` (the strict boundary is exact:
`o.rev = σ.rev = crev` is not compacted, `R-1` is) and `TestStrictRace` (25 s, 94,367 ok, 3 compacted at `ask`,
each followed by a linearizable read with header `> ask`; 0 compacted at revision 0), both PASS.

**F1 (precision, safe direction).** `W64 (σ.rev : Int)` wraps for `σ.rev ≥ 2^63`: with `σ.rev = 2^63`, `crev = 0`
the premise holds for every `o` (for `o.rev ≤ 0`, `sint.Z (rangeRev (W64 2^63) o.rev) = -2^63 < 0`), so for
`Q = True` (forced for serializable) the arm is vacuous: the caller owes `Ψe compactedDesc` unconditionally. The
axiom then claims less, not more: no false triple follows. But the docstrings' "never at revision 0" was false of
the Lean text there. With a linearized `kvReadAu`, the caller can put `kvRoom σ` (from `kvAu`'s commit,
`InvRequest.lean:1088-1090`) into `Q` and exclude the wrap, so K8-5's linearizable need stays derivable.

**The reviewer's alternative (offered to coordinator-E, not applied)**: the wrap-free premise
`0 < sint.Z o.base.rev ∧ sint.Z o.base.rev < crev ∧ crev ≤ (σ.rev : Int)` (or the current form plus
`σ.rev < 2^63`): the axiom would claim slightly more (true of Go: `ro.Rev ≤ 0` reads at `curRev ≥ compactMainRev`,
`curRev` a positive `int64`; provable in process, `rangeCompactedAt_kvState` has `l.length + 3 ≤ 2^63`), and
"never at revision 0" would hold for every `Q`. Also noted: `sint.Z o.base.rev ≤ σ.rev` is redundant without wrap.

**Decided by etcd-grove-03 (2026-11-30): no trusted-text change.** Done on the branch: (1) the two docstrings
(`etcdRangeSpecV`'s in `KVService.lean`, the C1 paragraph of `Serve_dist.wp_proof`'s in `ServeDist.lean`) say the
arm excludes revision 0 only when the fired state's revision is below `2^63` (e.g. `Q` carrying `kvRoom σ`),
citing F1; the Lean text outside docstrings is byte-identical (checked by comparing both files with the doc
comments removed). (2) `TestCompactedStress`'s racing check is strict (refuted iff the linearizable read after the
error has header `≤ ask`), as C1's `o.rev < σ.rev` (the reviewer's fix 3).
Run (60 s, 3-member cluster, 27 partitions, 25 restarts, 1324 compactions; log `/shared/tmp/gap1c/compacted-stress.log`):
PASS; revision 0: 231,399 linearizable and 116,133 serializable ok, 0 compacted; just above the committed
revision: 3 compacted, 0 refuted under the strict check; positive control 32,381 compacted.

**F1's wrap-free premise: a later cleanup, not a pending item** (coordinator-E, 2026-11-30 02:49Z). The reviewer's
alternative premise (`0 < o.rev < crev ≤ σ.rev`, or C1 plus `σ.rev < 2^63`) is an optional clarity follow-up for a
later cleanup pass of the trusted text, not an open item of GAP-1: the arm as landed is sound (F1 is in the safe
direction), and in the theorems over it the fired state's revision stays below `2^63` anyway, since the `2^48` step
bound of the executions keeps `σ.rev < 2^63`. A consumer that needs "never at revision 0" takes the bound from its
update `Q` (e.g. `kvRoom σ`) or from that step bound.
