# Request: `(*http.Server).Serve` over a listener that never delivers a connection

A proposal. Nothing imports it, and it is in no baseline.
Branch `p2-su-lisnone/2026-12-24`, on `p2-su-serve-fix` (`c2e9bf156c6`). File: `Proof/net/http/ServeNoConnProposal.lean`.

## Text

```lean
def ServerServe_noConnSpecOf (serve : val) : Prop :=
  ∀ (s : Loc) (sv : _root_.Perennial.net.http.Server) (l : GoInterface),
    ⊢ {{ s ↦ sv ∗ httpSrvCfgOk (GF := GF) sv ∗ ⌜sv.ErrorLog' ≠ null⌝ ∗ lisServe l (fun _ => iprop(False)) }}
        (App (App (Val serve) (Val #s)) (Val #l))
      {{ (err : GoInterface), RET #err; True }}

axiom ServerServe_noConn_implOk [_root_.Perennial.net.http.Assumptions] :
    ServerServe_noConnSpecOf (GF := GF) _root_.Perennial.net.http.Server.Serve.impl
```

- `lisServe l (fun _ => False)`: `Accept` of `l` never gives a connection. It fails, or does not return.
- The handler is not mentioned. It may be nil.
- `ErrorLog` is set, so (`httpSrvCfgOk`) it discards, as embed's does. Added after the independent review: with none, `Serve` logs a temporary
  `Accept` error through the standard logger, and really panics if that logger was given a writer that panics.
- No address and no HTTP protocol.
- The post says only that `Serve` does not panic. It does not say that `Serve` blocks until a close (partial correctness), nor
  that the error is not nil. It also holds if `Accept` fails with no close.
- No premise on net/http's initialization, as in `ServerServe_implOk`. Go initializes net/http before any package that calls it.

## Reason

embed (`server/embed/serve.go:205`) runs `srv.Serve(m.Match(cmux.HTTP1()))` beside `gs.Serve(m.Match(cmux.HTTP2()))` on one
port. Our clients send only gRPC, so the first listener delivers nothing. `ServerServe_implOk` still asks for an address with an
HTTP protocol that admits requests (`namesOnlyOk`), and for a proof of the whole handler.

## It is not derivable from the existing axiom

- `existing_of_handlerModel` (`ExpClient.lean`): a body that looks up the handler's method first meets the existing statement.
  That body panics on a nil handler, which the new statement allows. (That it fails the new statement is by reading.)
- One statement gives both: `httpSrvCfgOk` and (the old premises or `lisServe l False`): `gen_noConn`, `gen_existing`. It would
  replace the reviewed axiom and change its fingerprint. I recommend the separate axiom.
- **It could be a theorem instead.** The part `Net/` translates `Serve` with its real body. `Serve_noConn` (`NetNoConn.lean`)
  proves a similar statement of that body with no axiom of ours, not this one: it covers a nil `ErrorLog` only, takes package
  initialization facts and `context.WithValue`'s spec as hypotheses, has no HTTP/2 setup, and its `log.Printf` model does nothing. To use this, the main tree must translate `Serve` with its body, and trust or prove HTTP/2's setup and
  `ErrorLog`. That is a larger change of the trusted configuration.

## What `Serve` does with no connection (go1.27.3, `net/http/server.go:3529`)

| step | why it is safe |
|---|---|
| `l.(http2ExternalServerConfig)` | `lisServe`: `l` has no method `ServeConnFunc` |
| `testHookServerServe` | nil outside net/http's own tests |
| `onceCloseListener`, deferred `l.Close()` | `lisServe`: `Close` needs nothing |
| `setupHTTP2_Serve`; reads GODEBUG `http2server` | `TLSConfig`, `Protocols`, `TLSNextProto` are nil. The setting is a known one. Configuring HTTP/2 for an empty TLS configuration returns nil |
| `BaseContext`, `ConnContext` | nil by `httpSrvCfgOk` |
| `trackListener`, twice | the server's own mutex, map and wait group; the key is a pointer |
| `context.WithValue` | the key is a non-nil pointer |
| `Accept`'s error, `Temporary()` | `netErrOk` |
| log, then sleep and retry | `ErrorLog` is nil or discards; the error can be formatted (`netErrOk`) |
| `l.Addr()` | never called |
| `newConn`, `setState`, `go c.serve` | need a connection. Only `c.serve` reads `Handler` |

## Go program and output

`examples/stdlib/servelis/noconn_test.go`. Output: `/shared/tmp/ps2/p2-su-lisnone/gotest.log`. It also passes with `-race`.

- `TestCmuxGrpcOnly`: the motivating program. A real cmux over TCP, embed's matchers in embed's order, a real gRPC client. The
  handler is nil, then one that panics. HTTP1's listener delivered 0 connections, HTTP2's 1. `Serve` ran until the close, then returned
  `mux: server closed`.
- `TestServeAcceptFails`: three temporary errors, then a final one. Every mix of nil or discarding `ErrorLog`, HTTP/2 settings (also
  negative), timeouts (also negative) and `http2server=0`. No panic.

## Attack

**No program found that has a proof and panics.** Tried:

| attempt | outcome |
|---|---|
| a listener of the program's own, with bad methods | no `lisServe`: the predicate is sealed |
| the same server served twice | `s ↦ sv` is given to the axiom |
| `Accept` returning `nil, nil` | excluded: `False` |
| nil handler, panicking handler | never called (run) |
| standard logger with a writer that panics, nil `ErrorLog`, temporary error | **really panics** (`TestServeStdLoggerLimit`). Now excluded by the premise on `ErrorLog`. `ServerServe_implOk` allows it still: no proof reaches it, because none of the four routes (`log.SetOutput`, `log.Default().SetOutput`, `slog.SetDefault`, `zap.RedirectStdLog`) has a complete set of specs, but a spec of `log.Default` that gives an owned logger would refute that axiom |
| a matcher that always says no | a true use of the axiom |

Witness (`noConn_witness`): a body that calls `Accept` once and panics if it gets a connection meets the statement.

### A connection cut inside the preface

All 25 prefixes of the 24 bytes, from empty to whole. Each followed by EOF, by a reset, and by nothing; in one piece and byte by byte.
Tested on the matchers alone and through the mux over TCP (150 connections).

**`cmux.HTTP1()` matches none of them.**

- `ReadLine` does return a cut line with no error. The matcher then needs two spaces and a version that `ParseHTTPVersion` accepts.
- `ParseHTTPVersion` accepts only 8 bytes, `HTTP/X.Y`. So `HTTP/2`, `HTTP/2.` and `HTTP/2.0\r` fail. `HTTP/2.0` parses as 2, not 1.
- With nothing after the cut, it blocks up to 15 bytes and says no from 16 (the first line is whole).
- `cmux.HTTP2()` matches only the whole preface.
- Control: `GET / HTTP/1.1` does reach HTTP1's listener.

So `cmux.HTTP1.spec` is true for these inputs, and for the preface followed by anything. It still has **no proof**.

## Does the HTTP listener really deliver nothing? The preface law

Needed: `∀ cn W, grpcCliPI Svc cn W ⊢ ⌜cmux.prefaceOk W⌝`.

**It is not provable today.** `grpcCliPI` is an `opaque` (`InvGrpcWire.lean:505`). Its one law, the axiom `grpcCliPI_preface`, is the
converse: the preface may be written.

Which client writes the bytes? Both cases occur.

- **Axiomatized**: `ClientConn.Invoke` and `NewStream` are axioms. Their docstrings say they write as `grpcCliPI` says. Every etcd and
  k8s top-level result that uses gRPC rests on these only.
- **Proved model code**: `dialAddr` (`models/grpc/model_clientconn.go`), proved over its body. After an insecure handshake that writes
  nothing, it writes exactly the 24 bytes, in one write. `quepaxa_robust` uses it through the eager dial, and also uses `Invoke`.

So the model writes the preface first, but the sealed protocol does not say so, and `dialAddr`'s proof cannot help for what `Invoke` writes.

| option | axioms | what moves |
|---|---|---|
| A. a new axiom, the law | +1 | nothing else |
| B. make the opaque a value that carries both laws in its type | -1: `grpcCliPI_preface` becomes a theorem | meaning of `Invoke`, `NewStream`, `Server.Serve`, `bridge.New` |
| C. put `grpcCliP`, the protocol of the model, in its place, and prove `Invoke`, `NewStream` and `Serve` over the model | removes axioms | the same; a large job, already planned |

I recommend B. `ExpClient.lean` has it in small (`cliProto`, `cliProto_law`, `cliProto_preface`), with no axiom. The trust does not vanish:
it moves into the type of the opaque, and `Invoke` and `NewStream` then promise the preface too. **No such change is made here.**
The law is true of `grpcCliP`, the protocol the opaque stands for (`exp_law_intended`, proved).

Is it true of the real client (grpc v1.84.0, `http2_client.go:431`)?

- Connection closed or cut early: yes. What was sent is a prefix, and the law allows prefixes.
- TLS: no, a TLS hello comes first. Our specs ask for insecure credentials.
- Proxy (`HTTPS_PROXY`): real grpc sends `CONNECT` first, to the proxy's address. If that address is the etcd port itself, the HTTP listener does get
  a connection and the handler runs (the reviewer ran it). The model has no proxy. The law is then false of the real client. Every gRPC client of the etcd and k8s
  deployments is made with `grpc.WithNoProxy()` (`etcdstart/common.go:251`, `dist/client/auth.go:37`, `kube.go:48`, `examples/k8s/dist/store.go:64`), so it holds of them; no premise of
  the law says so (`notes/audit.md`, the row on `grpc.NewClient`: the option is recorded in the client's description, `.noProxy`). The
  axiom is not affected, since its premise is false then.
- Custom dialer: excluded by `NewClient`'s premises.

## The whole HTTP side

`exp_httpSide` (`ExpClient.lean`) proves `httpl := m.Match(cmux.HTTP1()); go srv.Serve(httpl)` for any handler, and the mux stays open for the
next `Match`. It has two hypotheses left: `cmux.HTTP1.spec` and the preface law. Its only axiom of ours is the proposed one.
The gRPC side needs no law (`exp_grpc`). Not covered: `startHandler`, `m.Serve`, the secure half, and the handler's construction.

## Trust rows

- One full `lake build`: passes. `etc/tcb-report.py --check` exits 1. Its 78 rows are the 78 the base branch has already.
- This proposal adds no row, because no result uses it. In use it adds one axiom row; no other axiom moves.
- That run was before two edits of the proposal's docstring. The file was rebuilt after them.
- The collections were not checked again.

## The independent review

`/shared/tmp/ps2/p2-su-review-lisnone/REPORT.md`: SOUND WITH FIXES. No program found that has a proof and panics. All its fixes are made: the premise on
`ErrorLog`, two additions to the docstring (what `Match` still needs, and that etcd's shutdown is not covered), and three claims corrected here. The reviewer also ran
1885 connections of real grpc clients in 13 configurations, many cut at random bytes, and 400 silent ones: none reached the HTTP listener.
