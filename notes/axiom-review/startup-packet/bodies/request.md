# Trust request (draft): the functions without a body on the path of etcd's `main`

Draft, not posted. Branch `p2-su-bodies/2026-12-25`, local, on `4f24219e816`. The Go is the pinned fork `886590a69970`, client_golang v1.24.1 and go1.27.3.

"No body" means that goose translated the function by name only. No `Assumptions` field then says what it runs, so a law stated for every `go.Semantics` is refuted by one that
makes the function panic. Such a law cannot be proved and could not soundly be an axiom. (An argument, not a Lean proof of each refutation.)

| Function | What is asked | Commit |
|---|---|---|
| `types.URLs.String` | nothing: translated and proved | `cd713c2ff54` |
| `etcdhttp.HandleVersion` | nothing: translated and proved | `3e5193f182e` |
| `etcdhttp.HandleDebug` | one trusted body, `serveVars`, with no axiom | `5b5c327beb1`, **not approved** |
| `etcdhttp.HandleMetrics` | one opaque body and **one axiom**, `promhttp.Handler.implOk`; one new package, three `[[skip]]`s | `ac5f7c86622`, **not approved** |
| `runtime.GOMAXPROCS`, `runtime.NumCPU` | two Go models in Perennial's overlay, no axiom | none: a Perennial change |
| `slices.Compact` | a change of goose's guard in Perennial | none: a Perennial change |

After the four commits, `embed.ServeClientsLaws` has `serveStop`, `preface` and `httpServe` left. `MainLaws` has `serveClients`, `handleInterrupts`, `notifySystemd`, `gomaxprocs`,
`numCPU`, `timeoutTransport`, `compact` and `sprintfEnabled`.

The programs below that refute stronger statements are cases of `refute/main.go`, beside this file. All were run, with go1.27.3.

## Rows, and what was built

Each commit was built in full, then its trust rows were compared with those of the commit before it. The base build fails in six modules, so `etc/tcb-report.py` refuses to run. The comparison
uses its Lean part (`etc/tcb-report.lean`) over 351 roots: all but the seven that import a failing module, among them `etcd_robust` and `k8s_robust` themselves.

| Commit | Axioms whose meaning changes | New | Configuration |
|---|---|---|---|
| `URLs.String` | **15**, below; no axiom's text changes | none | one name in `types.toml` |
| `HandleVersion` | 0 | none | one name in `etcdhttp.toml` |
| `HandleDebug` | 0 | one opaque, `serveVars.body` | two names, one `trusted` |
| `HandleMetrics` | 0 | **one axiom**, one opaque (`Handler.impl`) | two names and an import in `etcdhttp`; the package `promhttp`: one `trusted`, three `[[skip]]`s |

- **The 15**: `EtcdServer.leaseTimeToLive.implOk` and `.implOk_peerProto`, `EtcdServer.{monitorClusterVersions,monitorStorageVersion}.implOk`, `bootstrap.{wp_proofOne,wp_proofRestart,
  wp_proofUnserved,wp_proof_dist}`, `membership.RaftCluster.String.implOk`, `netutil.normalizeHost.implOk`, `rafthttp.addPeerToProber.implOk`, `storage.NewBackendQuota.wp_proof`,
  `txn.{WarnOfExpensiveRequest,WarnOfFailedRequest}.implOk`, `v3rpc.logUnaryRequestStats.implOk`. Their statements reach the `Assumptions` of `types`, which now say what `URLs.String` runs.
- **Importers**: 12387 modules for `types`, about 1300 for `etcdhttp` and `promhttp`. All were built, but for the six failing modules and what imports them.
- **Failures**: the same six modules as at the base at every commit, with the base's errors (missing proofs of `distDefaultHost.law` and of the main-branch laws, which this change does not touch).
- **Gates**: `etc/gates.sh` ends FAILED at the tip, as at the base. `tcb`, `pin`, `axiom-tok` and 59 collections cannot be judged: they need a build without failures, and read rows of an older commit. `omitted-inits` has
  the base's 79 problems. `model-param` stops because the module of `etcd_robust` is not built, and `reader-slot` because the Go sources of `raft-witness` were not fetched on the build machine. Every other gate passes.
- **The two gates that judge a new axiom**, run unchanged on the 351 roots: `axiom-tok` passes with the new axiom among 323. `pin` finds the new axiom's witness and nothing about it; it reports six
  unpinned entries of `*net.TCPConn` under `grpc.Server.Serve.wp_proof` and `http.ServerServe_implOk`, two axioms that these commits do not touch; the same six were reported before this branch.

## 1. `types.URLs.String`

```go
func (us URLs) String() string { return strings.Join(us.StringSlice(), ",") }   // client/pkg/types/urls.go:68
```

- **Statement** (unchanged): for at most one URL, plain (`http.urlRootPlain`), the call returns some string. `types.URLs.String.wp_proof`, over the proofs of `StringSlice` and
  `strings.Join`.
- **Configuration**: one method added to `translate` in `types.toml`. Nothing trusted.
- **Limit**: `afterStart` calls it with one URL. For more, `strings.Join` panics if the text is too long for an `int`, so the general statement needs a bound.

## 2. `etcdhttp.HandleVersion`

```go
func HandleVersion(mux *http.ServeMux, server etcdserver.Server) {   // version.go:30
	mux.HandleFunc(versionPath, versionHandler(server, serveVersion))
}
```

- **Statement** (unchanged): on a mux without `/version`, it registers one handler that `ServeMux.Handle` accepts. It does not say that serving it is safe.
- **Proved** over `HandleFunc_spec` and a new spec of `versionHandler`, `specReg`: it returns a function that is not nil.
- **One premise more**: `HandleFunc_spec` needs `net.http.godebugHttpmuxgo121 ≠ "1"`. So `embed.Etcd.serveClients.wp_linked` and `Stage1.serveClients_linked` (and its keepalive form) take it
  as `hmux`. At the member it is `Stage1.MainPremises.mux`, which the start already had.
- **Refutes a stronger one**: without "the mux has no `/version`", registering a pattern twice panics.

## 3. `etcdhttp.HandleDebug`

```go
func HandleDebug(mux *http.ServeMux) { mux.HandleFunc(varsPath, serveVars) }   // debug.go:27
func serveVars(w http.ResponseWriter, r *http.Request) { … expvar.Do(…) … }    // debug.go:31
```

- **Statement** (unchanged): as for `HandleVersion`, at `/debug/vars`.
- **Trusted**: `serveVars.impl := λ w r, serveVars.body w r`, with `serveVars.body` opaque. It says that `serveVars` is a function of two arguments. **No axiom.** No proof can run the
  handler, so nothing can be concluded from it.
- **Why it is needed**: `HandleFunc` panics on a nil function (run). With `serveVars` by name only, nothing says that it is not nil.
- **Why not the real body**: it calls `expvar.Do`. With `expvar` out of `imports`, goose's output names a package that is not there. With it in, the model runs `expvar`'s `init`, which registers
  `GET /debug/vars` on `http.DefaultServeMux` and is left out today (`etc/omitted-inits.txt`, class `before-main`: it "needs 689 lines"). That is the larger way, and the only one that could
  say what `/debug/vars` answers. No caller asks.

## 4. `etcdhttp.HandleMetrics`

```go
func HandleMetrics(mux *http.ServeMux) { mux.Handle(PathMetrics, promhttp.Handler()) }   // metrics.go:29
func Handler() http.Handler {                                                            // promhttp/http.go
	return InstrumentMetricHandler(prometheus.DefaultRegisterer, HandlerFor(prometheus.DefaultGatherer, HandlerOpts{}))
}
```

**The axiom**, on the opaque body `promhttp.Handler.impl`:

```lean
{{ isPkgInit promhttp ∗ embed.metricsRights }}  promhttp.Handler.impl #()  {{ (h : GoInterface), RET #h; ⌜http.handlerRegOk h⌝ }}
```

- **It says** that `Handler()` returns, without a panic, a handler that `ServeMux.Handle` accepts (not nil). It says nothing of what the handler does or of the registry.
- **The precondition is the point.** `Handler()` registers two metrics and panics on any error but `AlreadyRegisteredError`. `metricsRights` is the exclusive right to register those two IDs in the
  default registry; the call uses it up. The program has it from its start (`server.wp_initialize'_first`).
- **Refutes the axiom without the right**: a program that first registers a gauge called `promhttp_metric_handler_requests_total`. `Handler()` then panics (run).
- **Weakest that suffices**: `ServeMux.Handle` panics on a nil handler, so "not nil" cannot be dropped.
- **Satisfiable**: `promhttp.Handler.implOk_witness` proves the same statement of a body that returns a function doing nothing.
- **True by reading, not by proof**: `InstrumentMetricHandler` ends in `InstrumentHandlerCounter`, which returns a function literal as an `http.HandlerFunc`. `checkLabels` can panic, but only for a
  vector with a label other than `code` and `method`; this one has `code` alone.

**Configuration.** `promhttp` is a new package in `etc/goose.py`, names only except `pickDelegator` and its `init`. The initializer that is translated is proved (`promhttp/Init.lean`): it fills
`pickDelegator`, a slice of 32 functions. Three variables are `[[skip]]`ped, each without effect beyond itself: `gzipPool`, `errGatherPanicked` and the blank interface check at `http.go:106`.
The package used to be left out whole, so its line in `etc/omitted-inits.txt` (class `OTHER`, "proposed: translate") is gone. The three skips are not listed there: the script
does not list variables of a package that the model of the old deployment, `dist/server`, already has.

**Alternatives**

| | Cost |
|---|---|
| prove `Handler()` over its real body | the axiom goes. Needs `NewCounterVec`, `WithLabelValues`, `errors.As`, `HandlerFor`, `InstrumentHandlerCounter`, `InstrumentHandlerInFlight`, and in `checkLabels` also `MustCurryWith`, `NewConstMetric` and `Write`. Not costed |
| trust `HandleMetrics` whole | the axiom would also speak of the mux: stronger, for no gain |
| leave it as a hypothesis | `etcd_robust` over the real `main` cannot be closed |

**Not covered**: a second `HandleMetrics` in one process (the member with a health address), where the metrics are already registered; and serving `/metrics`.

## 5. `runtime.GOMAXPROCS` and `runtime.NumCPU`

```go
zap.Int("max-cpu-set", runtime.GOMAXPROCS(0)), zap.Int("max-cpu-available", runtime.NumCPU()),   // server/embed/etcd.go:330-331
```

- **Statement** (unchanged): each returns some `int`.
- **First proposed (superseded, see the correction), for Perennial's `TrustedCode/runtime.lean`**, listed as `trusted` beside `Gosched`:

```lean
def GOMAXPROCS.impl : val := λ: "n", ArbitraryInt
def NumCPU.impl : val := λ: <>, ArbitraryInt
```

- **Correction (2026-12-26): this `GOMAXPROCS.impl` is wrong.** `GOMAXPROCS(1 << 31)` ends the process (`procresize: invalid arg`), and this body returns. The drafted patch is stuck exactly
  where Go dies: `n > 0` and `int32(n) < 0`. The law here is about `GOMAXPROCS(0)` and is unaffected. It gives both functions a Go model in
  Perennial's overlay, not the two trusted bodies above: `perennial/1a-gomaxprocs-numcpu-gomodel.*`. (The trusted-body draft is retired: `perennial/old/`.)
- **A limit that stays (2026-12-26)**: gc ends a program that needs more than 10000 threads, and the model has no threads. `GOMAXPROCS(1 << 16)` and a garbage collection reach it. etcd passes 0.
  The gap is older than the patch, which records it in Perennial's `docs/KNOWN_LIMITATIONS.md`.

- **No axiom.** The two laws are theorems, also of the Go models (`perennial/LawsCheck.lean`). Proved of the bodies above, on Perennial's three standard axioms only: `lean/ProcsScratch.lean`, beside this file.
- **Faithful**: the value depends on the machine, its cgroup and earlier calls. The model has no processors, so setting their number has no other effect to state. An arbitrary value covers every
  one, at each call.
- **Refutes a stronger one**: "the same value at each call" is false: `GOMAXPROCS(1)`, then `GOMAXPROCS(0)`, gave 32 and 1. "A fixed number" is false of `NumCPU`: 32, and 1 under `taskset -c 0`.
  "At least 1" is true and etcd does not need it. Other programs do (`make(chan T, runtime.GOMAXPROCS(0))`), so the PR text offers it: `perennial/1a-option-positive-result.diff`.
- **Why an overlay** (corrected 2026-12-26): a Go model is the lower rung of Perennial's trust ladder. The reason given here before against it was wrong: the runtime calls neither function.
  In gc builds it returns 1, not the default choice 0:
  `testing` refuses a count below 1.
- **Not possible here**: `runtime` is Perennial's package, and a second one would declare the same names.
- **Alternative**: remove the two log fields from the fork, a change of the verified program.

## 6. `slices.Compact`

```go
func Compact[S ~[]E, E comparable](s S) S {   // slices.go:371
	if len(s) < 2 { return s }
	for k := 1; k < len(s); k++ {
		if s[k] == s[k-1] {
			s2 := s[k:]
			for k2 := 1; k2 < len(s2); k2++ {
				if s2[k2] != s2[k2-1] { s[k] = s2[k2]; k++ }
			}
			clear(s[k:])
			return s[:k]
		}
	}
	return s
}
```

- **What goose's guard lacks.** It refuses `s[k] = s2[k2]` (rule R4: gc does not copy by value when the two sides partially overlap). It accepts a copy between two elements of one slice, but
  decides "one slice" by the text of the two expressions (`sameBase`, `goose/modelcheck/modelcheck.go:349`). `s` and `s2` differ, and it does not know that `s2` is a reslice of `s`.
- **Correction (2026-12-26): there is a second reason for the same refusal.** The guard does not treat a type parameter `S ~[]E` as a slice, so inside `Compact` even `s[i] = s[j]` is refused.
  The drafted patch handles both, and its proof is for every element type: `perennial/2-modelcheck-reslice.*`.
- **That statement is the only one refused.** With that one statement let through, in a private copy of goose, the whole body translates (with Perennial's toolchain, go1.26.11).
- **Proposed**: count two bases as the same when one is a local defined once as a reslice of the other, and neither is reassigned or has its address taken. Both places are then elements of one
  array, so they coincide or are disjoint. It needs a rejected test with `s2` reassigned. The guard is trusted, so this needs a review.
- **Then the law is to be proved**, with no axiom. That proof is done for `[]string`: `Spec/slices/Compact.lean`'s triple holds
  of the text goose gives with the statement let through, on the three standard axioms only (`lean/CompactScratch.lean`). Perennial would want it for any comparable element type.
- **A proof here over a hand translation, without a trusted change: no.** The law is about `functions slices.Compact [S, E]`, and only a `FuncUnfold` assumption can say what that runs. Giving it a
  hand-written body is itself trusted code.
- **Statement** (unchanged, `Spec/slices/Compact.lean`): the result is the slice's prefix with each run reduced to one element, and the rest of the array is zeroed. `mergePaths` needs the value,
  since it decides which log outputs are opened.
- **Refutes a stronger one**: "the argument is unchanged" is false: `["a","a","b"]` is `["a","b",""]` afterwards (run).
- **Alternatives**: a source overlay that copies through a local (no change to goose, but an edited copy of the function to maintain), or `mergePaths` rewritten in the fork (a change of the verified
  program).
