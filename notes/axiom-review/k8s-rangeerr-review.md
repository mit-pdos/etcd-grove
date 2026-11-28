# Review: the view `Range`'s error arms (k8s dist GAP-1, K8-5's dist half)

Independent `axiom`-skill review, 2026-11-28, of the proposal in
[k8s-rangeerr-packet.md](k8s-rangeerr-packet.md) (branch `gap1-rangeerr/2026-11-28` @ `7534fc2058`; no Lean
changed). The reviewer read only the packet's §1-2 before reaching the verdicts below; §3-6 were read
afterwards, and the author's test (`examples/axiomcx/rangefuturerev/`) was neither run nor relied on. Go:
etcd fork `upamanyus/etcd` @ `18ab647b0` (`etc/goose.py`'s etcd pin), Go 1.27.3.

## Verdicts

| half | verdict |
|---|---|
| future revision (`Ψe futureRevDesc` owed only given `∃ σ, □ Q σ ∗ ⌜σ.rev < o.rev⌝`) | **SOUND** |
| compacted (`Ψe compactedDesc` owed only at a read above the compaction) | **SOUND WITH CONDITIONS**: in the form C1 below (`crev ≤ σ.rev`, non-strict, `crev` existential, never `σ.compacted`); the strict form is false of Go (test `TestCompactedAtCurrentRev`); the in-process conversion needs `crev ≤` the read log's revision (D2), which `rangeErrReply` does not carry today |

No counterexample to either proposed claim was found. One counterexample, in Go only, refutes the
*strict* reading of the compacted half (below), which §2 does not fix in writing.

## The reviewed text

**Future half** (packet §2, verbatim), replacing `etcdRangeSpecV`'s `□ ∀ d, Ψe d`
(`Proof/go_etcd_io/etcd/client/v3/KVService.lean:2456`, served by `Serve_dist.wp_proof`,
`.../examples/etcd/dist/ServeDist.lean:82`, through `etcdKvSvc`, `S2Interim.lean:93`):

```lean
fun _ (o : OpFull) Φ Ψe =>
  iprop((⌜v3rpc.rangeCheck o ≠ none⌝ -∗ □ ∀ d, Ψe d) ∗
    (□ ∀ d, ⌜d ≠ go_etcd_io.etcd.cache.v3.futureRevDesc⌝ → Ψe d) ∗
    ∃ Q : KVState → IProp GF, rangeUpdKV γk o Q ∗
      ((∃ σ : KVState, □ Q σ ∗ ⌜(σ.rev : Int) < sint.Z o.base.rev⌝) -∗
        Ψe go_etcd_io.etcd.cache.v3.futureRevDesc) ∗
      ∀ m : RangeRespM, rangeStOkV o Q m -∗ Φ m)
```

**Compacted half.** §2 gives no Lean text, only "`Ψe compactedDesc` owed only at a read above the
compaction ... same shape". The reviewer's reading, reviewed as **C1** (what K8-5 needs: a compacted answer
only for a range at a revision `> 0`, `k8s-dist-k8-scope.md` @ `ed9322fe25`, §2 K8-5 and §3 risks 1, 6):

```lean
    (□ ∀ d, ⌜d ≠ futureRevDesc⌝ → ⌜d ≠ compactedDesc⌝ → Ψe d) ∗
    ∃ Q, rangeUpdKV γk o Q ∗
      (((∃ σ, □ Q σ ∗ ⌜σ.rev < o.rev⌝) -∗ Ψe futureRevDesc) ∧
       ((∃ (σ : KVState) (crev : Int), □ Q σ ∗
           ⌜crev ≤ σ.rev ∧ sint.Z o.base.rev ≤ σ.rev ∧
            sint.Z (mvcc.rangeRev (W64 σ.rev) o.base.rev) < crev⌝) -∗ Ψe compactedDesc)) ∗ ...
```

(`∧` between the two arms, as `etcdRangeSpecEW` has, `KVService.lean:585`.) With `crev` existential the
premise is equivalent to `∃ σ, □ Q σ ∗ ⌜0 < o.rev ∧ o.rev < σ.rev⌝`. Two other readings were checked and
are **not** acceptable:

- **C2, strict** (`crev < σ.rev`, i.e. `o.rev + 1 < σ.rev`): false of Go. Compacting at the current
  revision `C` and ranging at `C - 1` answers `ErrCompacted` while the cluster sits at `C` for the whole
  call (`TestCompactedAtCurrentRev`: `C = 6`, the state's revision 6 before and after; output below).
- **C3, through `σ.compacted`** (`rangeRev σ.rev o.rev < σ.compacted`): the dist ghost keeps
  `compacted = 0` (`KVModelDefs.lean:897`; `k8s-dist-k8-scope.md` §1: `KHistI`'s `compacted = 0`), so the
  arm could never be fired and `compactedDesc` would never be owed, while Go answers it (33,033 times in
  `TestCompactedChaos`). Unsound.

## The Go code (at the pin)

- `server/storage/mvcc/kvstore_txn.go:46-63` `store.Read`: takes `s.mu.RLock` (released only in `End`,
  `:161-164`), snapshots `firstRev, rev := s.compactMainRev, s.currentRev` under `revMu`.
- `:69-83` `rangeKeys(…, curRev = tr.Rev(), …)`: `ErrFutureRev` iff `ro.Rev > curRev` (`:74-77`, first);
  then `rev <= 0 → rev = curRev`; `ErrCompacted` iff `rev < tr.s.compactMainRev` (`:81-83`; the live field,
  not the snapshot `firstRev`).
- `kvstore.go:272-284` `Compact` and `:292-314` `Restore` take `s.mu.Lock`, so neither runs inside a read
  txn: the live `compactMainRev` at `:81` is the snapshot's. `updateCompactRev` (`:197-224`) refuses
  `rev > currentRev`; `restore` raises `currentRev` to `compactMainRev`/`scheduledCompact` (`:370-385`)
  before `compactLockfree` (`:412`, its only caller). Hence the invariant **`compactMainRev ≤ currentRev`**,
  and so at every read `crev ≤ curRev`.
- `server/etcdserver/txn/range.go:47-57` `txn.Range`: one `kv.Read(ConcurrentReadTxMode)`, then
  `executeRange` → `txnRead.Range`; every option path (count-only, keys-only, full) goes through the checks
  above first.
- `server/etcdserver/v3_server.go:139-155` `EtcdServer.Range`: `LinearizableReadNotify` unless
  `r.Serializable`, returning its error before any read; then `txn.Range` under `doSerialize`.
- `server/etcdserver/read/read.go:74-146`: the loop swaps the notifier before `requestCurrentIndex`
  (`:111-117`), so the confirmed index is requested after the read registered; it waits
  `ApplyWait(confirmedIndex)` when `appliedIndex < confirmedIndex` (`:133-139`). `server.go:1947-1948`
  `setAppliedIndex` after `applyEntryNormal`; `:990` `applyWait.Trigger` after `applyAll`.
- `server/etcdserver/api/v3rpc/key.go:48-59` `kvServer.Range` → `togRPCError` (`util.go:98-108`):
  `mvcc.ErrFutureRev → ErrGRPCFutureRev`, `mvcc.ErrCompacted → ErrGRPCCompacted` (`util.go:45-46`); an
  unmapped error becomes `Unknown` with its own `Error()`, and no other server error's message is either
  description (`grep` of the tree: `rpctypes.ErrGRPCFutureRev`/`ErrGRPCCompacted` are produced in the
  server only by that map, and by `corrupt.go:606-610`, the corruption checker's HTTP client of `HashKV`).

## The questions

### Q1. Can a linearizable `KV/Range` return `ErrFutureRev` at a revision the read's state had reached?

**No.** The error is decided against the same `curRev` the read reads at (`kvstore_txn.go:61,69-77`), so
in Go `ErrFutureRev ⇒ o.rev > rev(the state read)`; the in-process proof fires `Q` at exactly that state
(`rangeErrReply`'s `□ Q (kvStateOf log lt)`, `rangeFutureAt o log`, `KVService.lean:559-569`;
`rangeErrReply_future`, `kubernetes/Defs.lean:253`, proved). The cross-machine content added is only what
the success arm already claims (the remote member's read state is the cluster's, at a point inside the
call): the error is produced after `LinearizableReadNotify` succeeded, never before it.

Cases examined:

- *ReadIndex completes before the member applies to it*: the loop waits on `ApplyWait(confirmedIndex)`;
  `appliedIndex` is set after the entry's mvcc write (`server.go:1947-1948`), so the store's `currentRev`
  is at least the confirmed index's state. Exercised by `TestRestartedMemberCatchUp` (reads hammered at a
  member that has just restarted and is replaying, or receiving a snapshot).
- *Member restart*: the store restarts at its backend's state (consistent index ≥ the raft snapshot's,
  `currentRev` never below `compactMainRev`/`scheduledCompact`, `kvstore.go:367-385`, the #17780 fix);
  WAL entries at or below the consistent index are applied to v2 only (`server.go:1936-1943`). The read
  index always comes from the current leader. `currentRev` never decreases across a restart.
- *Snapshot receipt*: `Restore` runs under `s.mu.Lock`, so no read sees its intermediate `currentRev = 1`.
- *Leader changes*: a pending read index fails with `ErrLeaderChanged` (another description); a new leader
  answers read indexes only after committing in its term (raft); `ReadOnlySafe` (the default; etcd never
  sets `ReadOnlyLeaseBased`).
- *Compaction*: moves only `compactMainRev`; the future check comes first.
- *Delay in the gRPC layer*: a delay moves the read's state later, never below a revision completed before
  the invocation. Exercised with the bridge's `PauseConnections`.
- *Negative revisions*: `o.rev ≤ 0` never gives `ErrFutureRev` (`currentRev ≥ 1` always).

Evidence (`k8s-rangeerr-review-gotest/rangeerr_test.go.txt`, output in `run-2026-11-28.txt`):
`TestLinFutureRevChaos` (60 s, 3 members, 6 writers; each `Put` returning `R` is followed by a
linearizable `Get(WithRev(R))` at a random member; nemesis: 69 leader moves, 17 member restarts with reads
aimed at the restarting member, 69 client-connection pauses, 69 compactions at the latest revision):
16,632 linearizable reads at completed revisions, **0 `ErrFutureRev`** (41 other errors: unavailable,
timeouts); positive control at `R + 1000`: 1,664/1,664 `ErrFutureRev`. `TestRestartedMemberCatchUp`
(6 rounds: stop a follower, 400-1400 writes past the snapshot count, restart it, 1.5 s of reads at the last
completed `R` from 8 goroutines): 20,141 linearizable reads, **0 `ErrFutureRev`**; 51,499 serializable
reads at the same `R`, **5,408 `ErrFutureRev`**.

### Q2. Does `rangeUpdKV` force `Q = True` on the serializable path?

**Yes.** `rangeUpdKV γ o Q := ⌜Q = fun _ => True⌝ ∨ (⌜o.base.serializable = false⌝ ∗ kvReadAu γ Q)`
(`KVService.lean:2431-2432`): a serializable request leaves only the left disjunct. The future arm's
premise is then `∃ σ, ⌜σ.rev < o.rev⌝`, which holds for any `o.rev ≥ 1` (σ at revision 0), i.e. it says
nothing linearized, and Go's `ErrFutureRev` needs `o.rev > curRev ≥ 1`. Needed: a lagging member answers
`ErrFutureRev` serializably at revisions the cluster completed (5,408 times above). (The left disjunct is
also open to a linearizable caller; it only makes that caller owe more.) Under C1 the compacted premise
with `Q = True` reduces to `0 < o.rev`: Go never answers `ErrCompacted` at `o.rev ≤ 0`, serializable or not
(`rev = curRev ≥ compactMainRev`).

### Q3. Other producers on a `Range`?

None that reaches the `/etcdserverpb.KV/Range` entry of `etcdKvSvc` other than mvcc's `rangeKeys` through
`togRPCError`. The rest:

- *Range inside `Txn`*: `txn.checkRange` (`txn/range.go:174-184`, from `txn.go:212`) and the txn's own
  `rangeKeys`: the `/etcdserverpb.KV/Txn` entry (`etcdTxnSpecV`), untouched by the proposal. Same facts
  hold there (snapshot `rv.Rev()`/`rv.FirstRev()`).
- *`RangeStream`*: another method, not in `etcdKvSvc`.
- *grpc-gateway*: an HTTP front end that calls the member's own gRPC `KV/Range` as a client, so its calls
  are ordinary calls of the entry; what it answers over HTTP is not a `Serve_dist` outcome.
- *grpcproxy* (`server/proxy/grpcproxy/kv.go:54`, its cache's `ErrCompacted`), *leasing*, the `cache`
  package (`cache/store.go:88,98`, `cache/cache.go:214`), the client's watch (`client/v3/watch.go:128-133`):
  separate processes or client-side; not in `Serve_dist`'s deployment.
- *Interceptors*: etcd's unary interceptor and grpc-prometheus produce neither description. (Client-side
  producers of a description, a context's or credentials' error, are `grpcInvokerOk`'s business:
  [7c1b-grpc](7c1b-grpc.md), [invoker-filled](invoker-filled.md); unchanged by this proposal.)
- `HashByRev` (`kvstore.go:178-181`), `updateCompactRev` (`:204-208`), `corrupt.go`: other methods.

### Q4. The compacted half: every ordering of compaction against the read

Go answers `ErrCompacted` at `rangeRev(curRev, o.rev) < compactMainRev`, and at that moment
`compactMainRev ≤ curRev` (the invariant above; a compaction cannot interleave inside the read txn,
`s.mu`). So: never at `o.rev ≤ 0`; at `o.rev > 0` only when `o.rev < crev ≤ σ.rev`, σ the state read (and
fired at, as in Q1). Orderings: compaction before the snapshot (counted, `crev ≤ curRev`); compaction after
`Read` but before the check (excluded by `s.mu`); compaction after the txn (irrelevant); restore with a
scheduled compaction (`currentRev` raised first). **C1 is true of Go**; C2 is false at `crev = σ.rev`;
C3 is unsound.

Evidence: `TestCompactedChaos` (60 s, 4 writers, compaction at the latest revision about every 15 ms,
4,000 compactions, readers on every member, linearizable and serializable, single key and prefix):
218,101 ranges at revision 0, **0 `ErrCompacted`**; 218,056 at revisions 0-4 below the latest, 33,033
`ErrCompacted` (non-vacuity). `TestCompactedAtCurrentRev`: `C = 6`, `Compact(6)`, `Get(WithRev(5))` →
`ErrCompacted` with the state at 6 throughout (C2's counterexample), `Get(WithRev(6))` ok, `Get(WithRev(7))`
→ `ErrFutureRev`.

**Condition on the in-process side (D2).** `rangeErrReply` carries the compaction revision as `□ E.Cp crev`
with `-1 ≤ crev` and `rangeCompactedAt o log crev` (`InvRead.lean:283-286`), but no `crev ≤ log.length - 1`.
Re-proving `etcdRangeSpecV_E`/`_M` for C1 needs that bound: from `rangeCompactedAt` alone one gets
`o.rev ≤ curRev` and `rangeRev < crev`, which at `o.rev ≤ 0` is `curRev < crev`, not refutable without it.
It is true of Go (above), so it belongs in mvcc's read spec (the `srvApi` read's compaction fact), proved or
stated there; until it is, `Serve_dist` would claim more than the proved in-process spec gives, and the
packet's "the docstring's argument does not change" would not hold for this half.

## What was not tried

- A Lean counterexample: none is due (no claim refuted; C2/C3 are not on the branch).
- Lease-based read index, learners, auth on (the entry is under `Γ.auth = false`), the gRPC proxy: outside
  the deployment, as the packet says.
- Failpoint-driven apply delays (`gofail` builds): the apply lag was exercised only by restarts and
  snapshot catch-up.

## Files

- `k8s-rangeerr-review-gotest/rangeerr_test.go.txt`: the four tests; run them from etcd's `tests` module at
  the pin (header of the file: copy to `tests/integration/axrevrangeerr/rangeerr_test.go`,
  `GOTOOLCHAIN=go1.27.3 go test ./integration/axrevrangeerr/ -v -count=1`, `AXREV_SECS` for the chaos
  length).
- `k8s-rangeerr-review-gotest/run-2026-11-28.txt`: the runs' summary lines.

## Comparison with the packet (read after the verdict)

The packet's §3 argument for the future half matches this review's. Not in the packet: the compacted half's
exact text and its condition (non-strict `crev ≤ σ.rev`, `crev` existential, not `σ.compacted`), and the
in-process obligation D2 for it.
