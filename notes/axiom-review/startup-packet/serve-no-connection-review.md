# Review: `ServerServe_noConn_implOk`

Reviewed at `a8202e1457c` (branch p2-su-lisnone/2026-12-24), Go go1.27.3, grpc v1.84.0, cmux v0.1.5.

## Verdict: SOUND WITH FIXES

I found no program that has a proof and panics. The fixes are to the text, plus one stronger premise that I recommend.

There is one case where the statement is false of Go: `ErrorLog` nil and the standard logger redirected to a writer that
panics. No proof can reach it today. One premise removes it, and etcd meets that premise.

## Findings

**1. False of Go with a nil `ErrorLog`, and the docstring names only one of three routes.** (`/shared/tmp/ps2/p2-su-review-lisnone/stdlog/main.go`, `stdlog.log`)
- `Accept` fails once with a temporary error. `Serve` then logs through the standard logger.
- `log.Default().SetOutput(w)` with a panicking `w`: `Serve` panics.
- `slog.SetDefault(...)` with a panicking handler: `Serve` panics. The program never names `log`.
- `zap.RedirectStdLog` also calls `log.SetOutput` (read, not run).
- With a discarding `ErrorLog`, `Serve` returns normally in both runs.
- Why no proof reaches it: `log.SetOutput` is not translated. `log.Default` is opaque with no claim. The model of `log/slog` has
  no `SetDefault`. `RedirectStdLog` is a name only. `log`'s initialization gives out nothing about `std`.
- `(*log.Logger).SetOutput` does have a proved spec in Perennial. So one future claim that `log.Default()` returns an owned
  logger would make this axiom, and `ServerServe_implOk`, refutable. No check watches for that.

**2. The docstring omits a premise.** It says `lisServe l (fun _ => False)` "is what `cmux.cMux.Match.spec` gives for `cmux.HTTP1.spec`'s
matcher". `Match` also needs `cmux.sentOk la P cmux.prefaceOk`: every client sends the HTTP/2 preface first. That is not
provable of `grpcCliPI` today, and `cmux.HTTP1.spec` has no proof. The request says both; the docstring says neither.

**3. The server is lost for good, so etcd's shutdown is not covered.** embed's `stopServers` calls `ss.http.Shutdown(ctx)`
(`server/embed/etcd.go:490`). The axiom takes `s ↦ sv` and returns nothing, so no proof can make that call. It is a limit of use,
not unsoundness. `ServerServe_implOk` has the same limit. The docstring says "nobody calls its `Shutdown`", but not that etcd does.

**4. A gRPC client can reach the HTTP listener through a proxy setting.** With `HTTPS_PROXY` set to the etcd port itself, a real
grpc client sent `CONNECT` there. The HTTP listener delivered 1 connection and the handler ran once.
- This does not touch the axiom: its premise is then false.
- It touches the law about clients. The request says `CONNECT` goes "to the proxy's address"; that address can be this port.
- I found no proxy premise in the gRPC client specs I searched (`InvGrpc*.lean`, `NewClient*.lean`).

## The seven questions

**1. Serve's path.** I read each step in the source. Each is covered.

| step | covered by |
|---|---|
| `l.(http2ExternalServerConfig)` | `lisSharedOk`: no method `ServeConnFunc` |
| `testHookServerServe` | not a premise; only net/http's own tests set it |
| `onceCloseListener`, the deferred `Close` | `lisSharedOk`: `Close` needs nothing, any thread |
| `setupHTTP2_Serve` | `httpSrvCfgOk`: `TLSConfig`, `Protocols`, `TLSNextProto`, `h2Config` are zero. `Configure` can fail only on a non-nil `CipherSuites`; here the TLS configuration is empty |
| `trackListener` | `s ↦ sv` with zero mutex, map and wait group; the map key is a pointer |
| `BaseContext`, `ConnContext` | zero |
| `Accept`, `Temporary()` | `lisAcceptOk`, `netErrOk` |
| logging | `ErrorLog` discards and its flag is owned whole; or nil: finding 1 |
| backoff | capped at 1 s, no overflow |

Other goroutines: `Close`, `Shutdown`, `SetKeepAlivesEnabled`, `RegisterOnShutdown` and a second `Serve` all need the server,
which the premise takes. I ran them together with `Serve`, 200 rounds with `-race`: no panic and no race. Only the listener's `Close` is shared, and
the contract allows it.

**2. The predicate `False` for a bad listener.** Not obtainable for any of these.

| listener | real Go | under the premise |
|---|---|---|
| nil interface | panics | excluded (`rev_nil`, proved) |
| `Accept` returns `nil, nil` | panics on the connection's goroutine | excluded (`rev_accept`, proved) |
| `Accept` panics | panics | excluded: the triple has a normal return only |
| nil `*TCPListener` | returns `invalid argument` | needs a proof of its methods; harmless anyway |
| connection and error together | returns the error | allowed; `Serve` ignores the connection; harmless |

- For a listener that does deliver: `lisServe_mono` needs a proof that every accepted connection is absurd. A silent client is
  covered: `protoPrefix` holds of the empty string for every protocol, so a silent connection proves nothing false.
- `Match()` with no matcher gives `False` too, and that is true of cmux.
- The seal matters less here than the docstring says. Even with the seal open, `Accept` must be proved never to give a connection.

**3. `s ↦ sv`.** It excludes every other use. Two of them are absurd (`rev_twice`, proved). It is not in the post, so a second
use is impossible. After a first `Serve` there is no way to get it back. `httpSrvCfgOk` fixes the unexported fields to zero.

**4. With `ServerServe_implOk`.** The pair is consistent: one body meets both, the old one at the literal record of the opaques
(`rev_both`, proved with Lean's three axioms only). Both have the post `True`, and each use consumes its server, so I see
nothing that the two prove together and neither should.

**5. GODEBUG.** Only `http2server` is read on this path. I ran 13 values, each in its own process (`http2server=0`, `1`, `junk`;
`http2debug`; `fips140=on`, `only`; others). No panic. I did not run the build tag `nethttpomithttp2`; by reading, it makes the setup empty.

**6. Programs that panic.** The nil interface, `nil, nil`, a panicking `Accept`, and finding 1. The first three contradict the premise. For
finding 1 the proof stops at the call that redirects the logger: it has no spec. This is by reading; I did not write that proof attempt.

**7. Does the HTTP listener really deliver nothing?** Yes, in every test but the proxy one.
- 1885 connections from real grpc clients, 13 configurations (window sizes, header list size, keepalive, odd authority and user
  agent, retries, health checks, idle timeout, no buffers, shared buffers). A relay cut them at random bytes, by close or by reset, and split the
  writes. All 1885 sent a prefix or an extension of the preface. HTTP listener: 0. gRPC listener: 768. Handler calls: 0.
- 400 clients that connect and send nothing (close, reset, half close, stay): 0. `Serve` still returns when the listener is closed.
- 500 connections with random bytes after the preface, and 200 TLS grpc clients on the plain port: 0.
- Any plain HTTP client of the port (`/health`, `/metrics`, `/version`) breaks the premise. The claim needs a closed world of gRPC clients.

## The request's claims

**Confirmed**
- The table of steps, `l.Addr()` never called, `Handler` never read: by reading.
- The author's Go tests: rerun with `-race`, all pass.
- Not derivable from the existing axiom: `existing_of_handlerModel` rebuilt. That this body fails the new statement is by reading only, as the request says.
- `gen_noConn`, `gen_existing`, `noConn_witness`, `exp_law_intended`: rebuilt, Lean's three axioms only.
- `exp_httpSide`: rebuilt; its only axiom of ours is the proposed one.
- `cmux.HTTP1()` matches no prefix of the preface, and nothing that extends it: by reading and by tests.
- `grpcCliPI` is opaque and its one law I found is the converse.

**Overstated or wrong**
- "`Serve_noConn` proves this statement of that body." It proves a similar one. It takes the server's fields as separate facts,
  a nil `ErrorLog`, five packages' initialization, `testHookServerServe` nil, and the spec of `context.WithValue` as a hypothesis. It has no HTTP/2
  setup. Its `log.Printf` is a model that does nothing, so it says nothing about finding 1.
- "`log.SetOutput` has no spec, so there is no proof." True, but not the only route: finding 1.
- Proxy, "to the proxy's address": incomplete, finding 4.

**Not confirmed**
- "78 rows, the same 78 as the base branch". I did not rerun the trust-base check.

## Fixes

1. **Recommended: add the premise `sv.ErrorLog' ≠ null` to the new axiom.** etcd always sets `ErrorLog`. The statement then has no known false
   case. If it is not taken, the docstring must list all routes: `log.SetOutput`, `log.Default()`, `slog.SetDefault`,
   `zap.RedirectStdLog`. A check should fail when one of them gets a spec, for `ServerServe_implOk` too.
2. **Required, docstring:** say that `Match` also needs `cmux.sentOk la P cmux.prefaceOk`, and that `cmux.HTTP1.spec` is not proved.
3. **Required, docstring:** say that etcd's `stopServers` calls `Shutdown` on this server, so the axiom cannot serve a proof of etcd's shutdown.
4. **Request:** correct the three overstated claims above.

## Not checked

- The option B for the preface law (a change to the gRPC opaque). It needs its own review.
- The secure half of embed, where the matcher is `Any` and this axiom does not apply.
- That `Accept` in the network model matches the kernel. I relied on the existing reviews.
- A process killed by SIGPIPE when standard error is a closed pipe and `ErrorLog` is nil. It is not a panic, and fix 1 removes it.
- The trust-base report, the collections, and a full build.

## Files

In `/shared/tmp/ps2/p2-su-review-lisnone/`: `zreview_test.go` (goes in `examples/stdlib/servelis/`), `go.log` (its first run; the bad-listener test
then crashed the process, as Go does for `nil, nil`), `go2.log` (that test in a child process, and the GODEBUG runs), `stdlog/main.go`,
`stdlog.log`, `ZReview.lean`, `ZReview2.lean`, `vm3.log`, `vm4.log`. My worktree is removed. No repository was changed.
