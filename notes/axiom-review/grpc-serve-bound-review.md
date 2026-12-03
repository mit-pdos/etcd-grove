<!-- Fresh review (helper r18, 2026-12-03) of the narrowed grpc.Server.Serve (∀ [ThreadBoundLe GF (2^30)]), branch grpc-serve-bound @ 7aef1d36b3, with the grpcdriver_robust/quepaxa_robust bound changes. Experiments in /shared/tmp/zeldovich-proving-3/grpc/r18/. Caveat 1 (loose docstring bounds) left for the Serve proof, which restates them. -->
# r18: soundness review of `grpc.Server.Serve.wp_proof` with the thread bound (F3)

Reviewer r18 (grpc track, zeldovich-proving-3), 2026-12-03. Read-only: no Lean was run, no repository
file or branch was touched. I read the branch `grpc-serve-bound/2026-12-03` at HEAD `7aef1d36b3` with
`git show`. Perennial is at `a8bbc4845e` (the worktree's `.lake/packages/perennial`). The only
experiment is in `r18/wg/` (Go's WaitGroup boundary).

## Verdict: SOUND WITH CAVEATS

- The bound excludes F3, with slack. Under `threadBound GF ≤ 2^30`, `serveWG` never exceeds `T` and
  `handlersWG` never exceeds `T - 1` (where `T = threadBound GF`). Both are well below what
  `WaitGroup.Add` requires (`< 2^31`).
- I found no other counter on Serve's path that overflows or gets stuck for an admitted client within
  `2^30` threads. I have no counterexample program.
- The placement and both top-level statement changes say what is intended.
- The caveats are minor and about documentation (§4). None affects soundness.

## 1. The WaitGroup counters under the bound

**What Add requires.** `WaitGroup.Add`'s spec
(`Perennial/Spec/sync/WaitGroup__Add.lean`, the `%Hbounds` conjunct) needs
`0 ≤ oldc + delta < 2^31`. When `oldc = 0`, it also needs no waiters.

This matches real Go exactly (go1.27.3, the pinned `GO_TOOLCHAIN`, test `r18/wg/main_test.go`):
- `Add` up to `2^31 - 1` passes;
- the next `Add(1)` panics with `sync: negative WaitGroup counter`.

**Thread accounting.** From `GooseLang/Threads.lean` and `BoundedLang.lean`:
- There are `T - 1` thread tokens. Adequacy covers only real executions with `state.threads < T`
  (`RealThreadsBelow`).
- A `Fork` with no fuel left stutters; it does not get stuck. So the model's forks in `Serve` cannot
  themselves make the axiom claim progress that does not exist.

**`serveWG`** (`models/grpc/server.go`):

| Line | Operation | Who holds the unit |
|---|---|---|
| :875 | `Add(1)` once per `Serve` call (only while `s.lis != nil`, under `s.mu`) | that `Serve` thread, until its deferred `Done` (:877) |
| :938 | `Add(1)` per accepted connection, in the `Serve` thread, before `go` | the forked goroutine, which calls `Done` (:941) after `handleRawConn` returns |

- `handleRawConn` forks `serveStreams` and returns (:999-1002), so the unit covers only the handshake
  phase.
- Each unit is held by a distinct live thread, plus at most one Add pending before its fork. So the
  counter after an Add is at most `live threads + 1 ≤ T ≤ 2^30`.
- One thread could hold two units only if user code ran synchronously inside a unit and called `Serve`
  again. The candidates are `creds.ServerHandshake` and stats handlers. Both are `stuck()` in the model
  (`model_choose.go`, `stuck`'s doc), so this cannot happen.
- The `oldc = 0` branch is never taken by the per-connection Add: the `Serve` thread's own unit keeps
  `oldc ≥ 1`.
- The `Serve`-entry Add is ordered against `stop`'s `serveWG.Wait()` (:1421). That Wait runs only
  after `closeListenersLocked` has set `s.lis = nil` (:1473), which `Serve` checks under `s.mu` before
  its Add.

**`handlersWG`:**
- `Add(1)` at :1008, in the reader goroutine (`HandleStreams` → `handle`), before forking the
  handler. `Done` is deferred in the handler goroutine (:1010).
- The model has one stream per connection: `HandleStreams` calls `handle(s)` once
  (`model_transport.go:909-923`).
- Units are 1:1 with live handler goroutines, plus one pending. So the counter is at most
  `(T - 2) + 1 < T`.

**Waits.** No `Wait` runs concurrently with these Adds in any proved program. Neither `Stop` nor
`GracefulStop` has a spec (`Spec/google_golang_org/grpc/` holds only `Server__{RegisterService,Serve,
printf,register,wrapUnaryHandler}`), so no verified program can call them. If they were ever
specified, `stop` waits on `handlersWG` only after `len(s.conns) == 0` (:1430-1439), that is, after
every reader that could Add has returned through `removeConn`.

**Conclusion for Q1.** With `T ≤ 2^30`, both counters stay `≤ 2^30 < 2^31`, so F3 is excluded. The
docstrings' bounds (`threadBound + 2` and `2·threadBound`) are looser than necessary but correct as
upper bounds. Even `2·2^30 = 2^31` meets "below `2^31`" only because the docstring says "below".
`ThreadBoundLe GF (2^31 - 2)` would also have sufficed; `2^30` leaves slack.

## 2. Other counters and bounds on Serve's path

None found that overflows, panics or gets stuck. What I checked:

- **Header block.** `readHeaderBlock` (`model_wire.go:172`) checks the length against
  `maxHeaderBlock` before `make`. `cutString` compares lengths in `uint64`. The `count` loop is
  bounded by the block's bytes.
- **`wireLen`** (`model_transport.go:972`) is at most 16 MiB. Int addition wraps anyway, and
  `modelChooseLength` returns any non-negative int.
- **Data frames.** `readData` (`model_wire.go:241`) compares lengths in `int64`. An over-limit
  payload is drained in pieces, never allocated.
- **Receive queue.** `recvQueue.put` (`model_transport.go:179`) is an unbounded `append`. A client can
  grow it without limit when the handler does not read. Perennial's `wp_slice_append`
  (`Golang/Theory/Slice.lean:1311`) has no length premise, and real Go would hit out-of-memory (a
  fatal error, not a panic, and outside the step bound anyway). This is not a counterexample to this
  axiom.
- **Timeouts.** `decodeTimeout` (`model_http_util.go:137`) takes at most 8 digits and clamps hours at
  `MaxInt64/Hour`; other units cannot overflow. `context.WithTimeout`, `time.AfterFunc` and
  `Time.Add` saturate; they do not panic.
- **Accept retry.** `tempDelay` doubles but is capped at 1 s (:907).
- **Stream ids.** There are no stream ids or HTTP/2 window counters in the model (one stream per
  connection).
- **Maps.** The `s.conns` and `s.lis` maps have no counters.
- **`int32`/`uint32` fields.** The `serverOptions` fields (`maxConcurrentStreams`, window sizes,
  `numServerWorkers`) are not read on the modelled path.
- **Forks.** The forks in `Serve`, `handleRawConn`, `serveStreams`, `serveStreams`' handler, and the
  timers stutter at the bound instead of getting stuck (`BoundedLang.lean` header).
- **Concrete program.** I found none. Every remaining unbounded resource is memory, and real grpc-go
  fails on memory with a fatal error, not a panic.

## 3. Placement and the top-level statements

**Placement.** `∀ [ThreadBoundLe GF (2 ^ 30)]` sits inside the abbrev's body. In the spec's section,
the only source of a `ThreadGS GF` instance is `hG`
(`GooseLocalGS.goose_threadGS`, `Lifting.lean:749-754`). So the class is about the same thread
ghost state the WP uses, and a caller cannot satisfy it vacuously with an unrelated `ThreadGS`.

**Callers.** Every caller supplies the instance from a real bound:

| Caller | Source of the bound |
|---|---|
| `etcdstart/Serve.lean` | `Htb : threadBound ≤ 2^28` |
| `cluster3/StartMember.lean` | `Htb : threadBound ≤ 2^28` |
| grpcdriver | `hT` (`threadBound = grpcThreads = 2^30`) |
| QuePaxa | `hT` from `robust_of_distProtoLisRBTE`'s new obligation (`threadBound ≤ quepaxaThreads`) |

- `grpcdriver.Server.spec` and the QuePaxa lemmas thread the instance through as a binder. Nothing
  derives it from nothing.
- `grpcdriver_robust.spec`'s text is unchanged; only `grpcThreads` moves from `2^31` to `2^30`. That
  is intended: `Robust` at `2^30` covers every execution with fewer than `2^30` live threads per
  machine.
- The client's WaitGroup (`≤ 2^31`) is weakened explicitly (`Nat.le_trans hTb`).

**QuePaxa.** The old statement quantified over every `threads`, so it claimed robustness for any
thread bound. That was true only through the false F3 axiom. The new statement fixes it at
`quepaxaThreads = 2^30`. This is a genuine weakening, documented as intended in the header ("Threads:
fewer than `2 ^ 30` per machine"). The `¬ d.WF` branch uses `quepaxaThreads` vacuously.

**Tier.** `quepaxaThreads` moved to a defs module (`TopLevelDefs.lean`), which the Spec imports, as
the layout rule asks.

## 4. Caveats (no soundness impact)

1. **Loose docstring bounds.** The docstrings (`Spec/google_golang_org/grpc/Server__Serve.lean`,
   `grpcdriver/TopLevelDefs.lean`, `quepaxanet/TopLevelDefs.lean`, the QuePaxa statement header)
   state `threadBound + 2` and `2 * threadBound`. The tight figures are `≤ threadBound` and
   `< threadBound`. "2 · threadBound" with `threadBound = 2^30` is exactly `2^31`, which reads as
   borderline. It is fine only because the text says "below". Consider stating the tight figures.
2. **SpecPlan does not converge yet.** `SpecPlan/Spec/google_golang_org/grpc/Server__Serve.lean` does
   not take the bound (REVIEW-INPUT notes this). The ledger entry exists, so this is only a
   convergence item.
3. **What the argument depends on.** The argument relies on the model's one-stream-per-connection
   design and on creds and stats handlers being `stuck`. If the model gains multiplexed streams or
   real creds, recheck the per-thread accounting. The `2^30` slack (a factor of 2 under `2^31`)
   covers up to two units per thread.
4. **Stop and GracefulStop are not covered.** These remarks are outside this axiom. If either is ever
   specified, its interaction with `Serve`'s Adds needs the argument in §1 (Waits) made explicit.
