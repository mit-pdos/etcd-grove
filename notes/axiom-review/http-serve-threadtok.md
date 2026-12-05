# `http.Serve_spec` lends each handler invocation a thread token (#85 S1): is the mint sound?

Reviewed 2026-12-05 by an independent `axiom`-skill reviewer for the #85 lead, on branch
`i85-s1/2026-12-05` at `f631f0469a` (the change under review: `9d9dd56777`). Perennial pin
`e52e4905b`. Go: go1.27.3
(`/root/go/pkg/mod/golang.org/toolchain@v0.0.1-go1.27.3.linux-amd64/src`).

## The change

`http.Serve_spec` (`Proof/net/http/Boundary.lean`, axiom `http.Serve_ok`, `Proof/net/http/Axioms.lean`):
the handler premise goes from `handlerOk H a Rs h` to `handlerOk H a iprop(Rs ∗ threadTok) h`; the
caller still supplies `httpProcSlots` copies of `Rs` and no thread token. So each `ServeHTTP`
invocation gets one whole `threadTok` (`threadToks 1`) that the axiom makes, and gives it back in its
post (`handlerOk`'s post is `Rs ∗ handlerDone …`, panic included). The six callers only frame the
token (`handlerOk_frame`); none uses it yet.

## Verdict: **survives**

The tokens the axiom hands out are not a mint the semantics lacks: they are the tokens Perennial's own
`Fork` rule gives every forked goroutine, and Go runs every invocation on a goroutine `Serve` forked,
one invocation at a time per goroutine. A proof of `Serve`'s body would derive the S1 statement, and
the `Net/` part has such a proof (of the HTTP/1 path, over the same go1.27 code). No attack below
reaches `False` or a panicking program. S1 needs no change for soundness. There is one process item
(the axiom-tok gate, at the end).

## The central argument

**What a thread token is** (`.lake/packages/perennial/Perennial/GooseLang/Threads.lean`, module
header; `BoundedLang.lean`; `Lifting.lean`). There are `T - 1` tokens in all (`T = threadBound GF`,
fixed by the adequacy theorem). The main thread holds one; the rest are the *thread fuel* the state
interpretation owns. `threadToks n ⊢ ⌜n < T⌝` (`threadToks_lt`), so `threadToks T ⊢ False`
(`threadBound_elim`). `Fork e` takes one token out of the fuel and gives it to the forked thread
**for nothing**: `wp_fork_tok_body : ▷ (threadTok -∗ WP e {{ v, ⌜¬panic⌝ ∗ threadTok }}) -∗ ▷ Φ #() -∗
WP Fork e {{ Φ }}` (`Lifting.lean:2047`); the forking thread supplies no token. `ThreadExit` gives a
token back (`wp_ThreadExit`). When the fuel is empty, `Fork` stutters (`forkStutter`). The adequacy
theorem covers only executions with fewer than `T` live threads (`RealThreadsBelow`). In those
executions every token in existence stands for a live thread, or for fuel.

**So "minting" per forked goroutine is the logic's native rule.** A spec that hands a token to code
running on a goroutine the callee forks, and takes it back before that goroutine runs the next
such code or exits, is derivable from the body: fork with `wp_fork_tok_body`, give the forked
goroutine's token to the code, take it back. This needs two facts about the Go code, both checked:

1. *Every invocation of `h.ServeHTTP` runs on a goroutine `Serve` forked, never on `Serve`'s caller.*
   `http.Serve` is `(&Server{Handler: h}).Serve(l)` (`net/http/server.go:3036-3039`), whose loop
   only accepts and forks: `go c.serve(connCtx)` (`:3604`). HTTP/1: `c.serve` (`:1949`) calls
   `serverHandler{c.server}.ServeHTTP(w, w.req)` (`:2157`, through `:3436`) on its own goroutine.
   HTTP/2 (ALPN `:2024-2031`, h2c `:2270-2274`): `c.serve`'s goroutine runs the `serverConn` loop,
   which forks `go sc.runHandler(...)` for each stream (`internal/http2/server.go:2005` the h2c
   upgrade's first request, `:2255` `scheduleHandler`, `:2290` `handlerDone`'s queued starts,
   `:3129` push), and `runHandler` (`:2300`, "Run on its own goroutine") calls the handler there.
   The handlers the server substitutes (`handleHeaderListTooLong`, `serve400Handler`, `:1973-1979`)
   are not `h`.
2. *At most one invocation at a time per goroutine, and the token comes back before the goroutine
   goes on.* HTTP/1 serves a connection's requests one after the other (`:2150-2157`, "we might as
   well run the handler in this goroutine": no pipelining in parallel), and each invocation's post
   returns the token before the next starts. HTTP/2: one goroutine per stream, one invocation each;
   after it, `runHandler` exits. A handler that panics: `c.serve`'s deferred `recover` (`:1956`) or
   `runHandler`'s (`internal/http2/server.go:2315`) catches it; `handlerOk`'s post gives the token back on a panic too, so the
   goroutine has it for its `ThreadExit`.

Nothing in the server claims part of the goroutine's token for itself. The only `sync.WaitGroup` in
`server.go` is `listenerGroup` (`:3210`, `Add` at `:3747`, one per `Serve` call), and
`internal/http2/server.go` has none. The connection tracking (`trackConn`, `activeConn`) is a map.
So in a body proof the whole token is free to give to the handler. This is unlike gRPC, below.

**The derivation exists, over the real code.** The `Net/` part's proved `Server.Serve.wp_proof`
(`Net/Proof/net/http/Server__Serve.lean:46`, a `theorem` with no `sorry`, over the go1.27
translation of `Server.Serve`; HTTP/2 not configured there) forks each connection's
`conn.serve` with `iapply wp_fork_tok_body` (`:149`) and passes that `Htok` to `conn.serve`'s spec
(`Net/Spec/net/http/conn__serve.lean:50-53`: pre `… ∗ threadTok`, post `threadTok`), which lends it
to the handler (`servePre`'s `threadTok`, `Net/Proof/net/http/ProtoDefs.lean:337`, returned in
`serveDone`). That is exactly S1's shape.

**Go check.** `examples/axiomcx/servethread/servethread_test.go`, rerun by me at go1.27.3: PASS.

```
HTTP/1: 5 requests on 127.0.0.1:50926, all on goroutine 11 (created by net/http.(*Server).Serve in goroutine 9); Serve's goroutine 9
HTTP/1: two concurrent connections ... on goroutines 14, 13 (both in the handler at once); Serve's goroutine 36
HTTP/2 stream /s0..s3 on one connection: goroutines 26, 82, 83, 60 (created by net/http/internal/http2.(*serverConn).scheduleHandler in goroutine 43)
```

The test checks both facts: the handler never runs on `Serve`'s goroutine, a keep-alive connection
reuses one goroutine sequentially, and concurrent connections and streams run on distinct goroutines.
It forces the concurrency with barriers, so it is deterministic.

## Attacks tried

1. **Pile up tokens to reach `threadToks T ⊢ False`** (the brief's attack). Take `Rs := True` (the
   caller can supply `2^29` copies). The handler opens an invariant `∃ n, c ↦ n ∗ threadToks n`,
   deposits its token, closes the invariant and blocks forever (`select {}`, which a partial-correctness
   WP allows). With unboundedly many concurrent requests, the hope was that tokens would pile up
   past `T - 1`. **Fails.** The logic never sees more tokens than it can hold. On every deposit,
   `threadToks (n+1) ⊢ ⌜n+1 < T⌝` is just a fact; the case `n + 1 ≥ T` is discharged by `False`
   *inside that invocation's proof*, which proves only that invocation's own WP, vacuously. Nothing
   reaches `Main`'s proof. `Main` can open the invariant too, but it only ever learns
   `n + (its own tokens) < T`, which is true. On the semantic side, each deposited token is (by
   fact 1) a live forked goroutine that is now blocked. A `T`-th one requires `T` live threads, which
   is outside `RealThreadsBelow` (and in the bounded semantics `Fork` stutters on empty fuel, so
   the T-th connection's goroutine never starts). This holds for any `Fork` in any program. The
   identical program with the handler written as a plain `go f()` body is provable with
   `wp_fork_tok_body` alone and is equally harmless.
2. **Pick `Rs` so that `Rs ∗ threadTok ⊢ False`, making every handler vacuous** (the
   `grpc.serve`-pool shape, `notes/per-type-blockers.md` (a)). The caller must supply
   `httpProcSlots = 2^29` copies of `Rs`. An `Rs` that conflicts with *every* token would need all
   `T - 1` slots (for example, persisted slot fragments: `threadTokList` keys are exclusive, and the
   authoritative map is discarded at `thread_init`, so a fragment can be made persistent only by
   giving up the token that holds it). Holding all of them is already `False` in the caller. An `Rs`
   conflicting with *one* slot `k` (the caller persists its own token's slot) only shows that the
   handler's slot is not `k`, which is true, since fuel never holds a slot the program owns. **Fails.**
   (Unlike the old grpc pool, the copy count here is fixed by the axiom, not chosen by the caller.)
3. **A handler invocation on a goroutine `Serve` did not fork** (then the token would have no
   thread behind it). `Server.Serve`'s loop (`:3529-3606`) never calls the handler. Every call site of
   `h.ServeHTTP` reachable from `Serve` is on `c.serve`'s goroutine (HTTP/1) or a `runHandler`
   goroutine (HTTP/2). `http3ServerHandler` (`:3866`) is not reached by `http.Serve`. `TimeoutHandler`
   (`:4079`) forks its own goroutine, but only when it *is* `h`: its `ServeHTTP` is then the
   invocation, on `Serve`'s goroutine, and the inner run is the program's business. **Fails.**
4. **Two concurrent invocations on one goroutine** (then one token would be lent twice): HTTP/1 runs
   no requests in parallel (`:2150-2157`); HTTP/2 forks a goroutine per stream. **Fails.**
5. **Token swapping / level games.** The handler may return a different token than it got, or split
   levels into a leveled pool (`tokJoinL`, `threadPool`). Both are exactly what a forked goroutine's
   body may do under `wp_fork_tok_body` (`ThreadExit` takes any whole token). **Fails** (no new power).
6. **Counter bounds backed by tokens** (`WaitGroup` counter `< 2^31` via `lendLaw_ctr`, reader slots
   `< actualMaxReaders`): with one token per live goroutine, the counted bound is the live-thread
   bound, true in covered executions. **Fails.**
7. **Cross-world** (skill step 3): `threadTok` is ghost state of the run's `ThreadGS`, not a heap
   cell, and the spec has no entailment from persistent points-tos to a pure fact. Not applicable.
8. **Crash / distributed generations**: `ThreadGS` is per generation (`goose_crash_step`). A handler's
   token belongs to the generation whose `Serve` forked its goroutine, and a crash kills both.
   Nothing changes.

Not tried: a Lean derivation. There was no gap to make concrete, and the `Net/` proof above already
gives the positive derivation, for HTTP/1, over the real code.

## Comparison (brief item 3)

- **gRPC** (`grpc.Server.Serve.wp_proof`, axiom; design `InvGrpcHandlersWG.lean`): each run gets
  `threadTokBelowTop`, the goroutine's token without its top level. That top level stays in
  `handlersWG`'s invariant because grpc's server (`models/grpc/server.go:151`) **counts** its handler
  goroutines in a wait group (`handlersWG`), and the counter's bound needs one token level per unit.
  The token still comes from the goroutine's own fork, not from the caller. net/http has no such
  counter (above), so the whole token is right for it. Same principle, different code.
- **`Net/`'s `Serve.spec`** (`Net/Spec/net/http/Serve.lean`, `conn.serve`, `servePre`): each run gets
  the connection goroutine's whole `threadTok`. It is proved for `Server.Serve`/`conn.serve`
  (`wp_fork_tok_body`), and its remaining axiom `Perennial.net.http.Serve.wp_proof` has the gate entry
  `2:*:handedtoacallback1/supplieddirectly0` ("the goroutine net/http's server forks per connection
  … `Serve` takes none and mints none", `etc/axiom-tok-allow.txt:146`). S1 is the same statement for
  the main tree.
- **SpecPlan F1** (`SpecPlan/Spec/net/http/Serve.lean`, `Api.lean:68-73`: the caller gives a pool
  `handlerPool p n` made from its own `threadToks n`, and each run draws one). This is **not more
  sound than S1, and its rationale does not hold.** (a) SpecPlan's `handlerOk` hands every run a
  `threadTok` through `servePre` (`Api.lean:338-343,353-358`) whatever `n` is. At `n = 0` (pool from
  `threadToks 0`, free by `threadToks_zero`) the runs get tokens with nothing paid, which is S1. (b)
  Its stated physical premise, "net/http runs at most `n` handlers of one `Serve` at once", is false
  for a caller-chosen `n`: Go has no such limit (the `grpc.serve` pool blocker's second bullet). It
  is harmless only because nothing in the logic reads the pool back. (c) For useful `n` the caller
  cannot pay: a program's main thread holds one token, and the others are forked goroutines' own. So
  F1 amounts to S1 plus a resource the caller gives away and a false docstring. The "no token from
  nothing" worry is answered by the fork rule itself: a forked goroutine's token always comes "from
  nothing" in this sense (from the fuel), and that is sound because fuel and live threads are
  accounted for together. **Recommendation:** SpecPlan's `Serve.spec` should converge to S1's form
  (runs lent their forked goroutine's token; no pool), with its header's F1 paragraph corrected (a
  ledger entry, `notes/specs-only/ledger.md`, before the edit). That is the lead's call.

**The sound form of S1 is S1 as written.** The caller-pool alternative the brief floats (the caller
passes `httpProcSlots` copies of `Rs ∗ threadTok` from its own tokens) would be unsatisfiable: the
caller would need `2^29` tokens, and with `T ≤ 2^29` (`threadToks n ⊢ n < T`) it can never have them.

## Notes for the lead (not soundness findings)

- **axiom-tok gate.** `http.Serve_ok` now hands a token to a callback, which the gate (rule 2)
  presumably reports as `2:*:handedtoacallback1/supplieddirectly0`. Its allow file has that key for
  the `Net/` part's `Perennial.net.http.Serve.wp_proof` (`:146`) but not for `http.Serve_ok`, and the
  branch adds none. I did not run the gate (it needs a full build and `.lake/tcb.json`). Run
  `etc/gates.sh` before landing; if the finding appears, add an `entry` for `http.Serve_ok` with the
  reason above (the token of `go c.serve`'s / `go sc.runHandler`'s goroutine, returned in the post).
- Docstring nit: "as the model's `Fork` gives a forked thread its token (`wp_fork_tok`)". The rule
  that gives the forked *body* the token is `wp_fork_tok_body` (`wp_fork_tok` gives it to a
  continuation that splits it). Optional.
- A side effect worth knowing: with a token in every run, the `httpProcSlots = 2^29` concurrency bound
  (the user-approved physical fact (A), `Boundary.lean:67,397`) becomes derivable inside the logic
  under `[ThreadBoundLe GF (2^29)]`. The `Rs` copies could later be tied to it, which would retire
  that physical assumption. Out of scope here.
