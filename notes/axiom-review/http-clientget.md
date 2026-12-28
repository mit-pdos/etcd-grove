# Review: `http.ClientGet_spec`, a whole-function `Client.Get` (T1 of #85, 2026-12-04)

**Target.** The proposed trusted triple `http.ClientGet_spec` (axiom `http.ClientGet_ok`), with its definitions
`clientAt`, `redirLastOk`, `urlPathPlain`, `getReq`: the exact text in `notes/axiom-review/t1-t4-draft.md` ("T1"),
from the note's draft (`notes/bootstrap-imb-leg.md` §2 T1, branch `i85-imb/2026-12-04` at `75510910d1`). It needs T0
(`ErrUseLastResponse` translated). Read with the HTTP boundary it reuses (`roundTripperOk`, `respAt`, `respReader`,
`respCloser`, `errStrOk`, `httpProtoAt`, `respRead_spec`, `ReadAll_resp_spec`, `RespClose_spec`, `RespCloseAny_spec`,
`respReadAny_of_spec`, `ReadAll_any_spec`; `Proof/net/http/Boundary.lean` on `lean` at `0386a3c8c4`) against go1.27.3
`net/http/client.go` (`Get` 486, `do` 609-767, `send` 176-310, `setRequestCancel` 358, `redirectBehavior`). Its one
intended client: etcd's `getClusterFromRemotePeers` (`server/etcdserver/cluster_util.go:76-123`). By the `axiom`
skill, for coordinator-E and Upamanyu (#85 7404301648).

**Claims.** (a) `Get` returns an error or a response, never panics (for a client of `clientAt`, a `*http.Transport`
round tripper of `roundTripperOk`, a URL `"http://" ++ a ++ path` with `urlHostOk a`, `path` starting with `/` and
`urlPathPlain`); (b) the error's `Error()` returns, in a well-formed tree, with no `Format`; (c) a response is the
answer to one `GET` of `getReq a path` (`a`, `path`, no header, no body) at the address `a`: its status `st` and
`□ ∃ w, resp R γk st w` of the address's protocol, its headers the protocol's `rhdr` up to Go's own keys, a non-`nil`
body whose reads are a prefix of `w` (until an error), closable from any goroutine any number of times; (d) a `3xx`
is that answer, not followed; (e) nothing of the client is consumed.

**Evidence.** `examples/axiomcx/clientget/` (`go test`, go1.27.3, 2026-12-04, PASS): etcd's client
(`NewClient`: `Transport`, `Timeout`, `CheckRedirect` returning `http.ErrUseLastResponse`) over a
`&http.Transport{Proxy: ProxyFromEnvironment}`, against a real `http.Serve` on a loopback listener, with `Timeout`
`0` and `300ms`:

| case | `Get` returns | the body read |
|---|---|---|
| `200` with a JSON body and `X-Etcd-Cluster-ID` | err nil, 200, the header (canonical `X-Etcd-Cluster-Id`; Go adds `Date`, `Content-Length`, `Content-Type`) | the handler's bytes |
| `201`, `204`, `400`, `403`, `404`, `410`, `412`, `500`, `503`; the mux's `404` | err nil, the handler's status | the handler's bytes (`204`: empty, a prefix) |
| a 1 MiB body | err nil | all of it |
| over-long: `Content-Length: 5`, one `Write` of 10 bytes / `Write`s of 5 and 5 | err nil, 200 | `""` then `unexpected EOF` (the server refused the whole `Write`, `ErrContentLength`) / `01234`, no error |
| truncated: `Content-Length: 100`, 10 bytes, `ErrAbortHandler`; or chunked, 10 bytes, abort | err nil, 200 | the 10 bytes, then `unexpected EOF` |
| `301`, `302`, `303`, `307`, `308` with `Location: /target` | err nil, the `3xx`, its `Location` | the `3xx`'s body; `/target` never requested |
| `302` without `Location` | err nil, `302` | its body |
| `302` with an unparsable `Location` | err `*url.Error` ("failed to parse Location header"), resp nil | — |
| headers later than `Timeout` | err `*url.Error`, `Timeout()` ("Client.Timeout exceeded while awaiting headers") | — |
| body paused past `Timeout` | err nil, 200 | the 5 bytes sent, then "context deadline exceeded (Client.Timeout ... while reading body)" |
| no listener | err (`connection refused`) | — |
| `CheckRedirect` returning `fmt.Errorf("w: %w", ErrUseLastResponse)` | the `302` **and** an error (Go 1 compatibility) | — |
| 265 paths (`/` then every byte but `?`, `#`, `%`; `//x`, `/a/../b`, `/a b`, `/é`, invalid UTF-8, ...) | the handler's `r.URL.Path` is the path, or (33 control bytes) `url.Parse` fails | — |

The server saw only `GET`s with Go's own headers (`User-Agent`, `Accept-Encoding`): no `Authorization`, `Referer`,
`Cookie`. Every body was readable once, then `Close` twice, then `Read` gave an error. The body is a
`*http.cancelTimerBody` with a `Timeout`, else the transport's `*http.bodyEOFSignal`.

## Verdict: survives (with the caveats below)

No counterexample. Every claim held in Go; each attack below failed on Go's code or a premise.

## Attacks tried

1. **A redirect followed to another address** (whose protocol the post would misattribute). `do` calls
   `checkRedirect` before any second request and returns `resp, nil` on `err == ErrUseLastResponse`
   (`client.go:716`): measured, the target is never requested. A closure returning a *wrapped* sentinel gives the
   Go 1 path (the `3xx` **and** an error, its body closed, `client.go:731-739`): `redirLastOk` asks for the variable's
   own value (a WP whose post is `globalAddr ErrUseLastResponse ↦□ e -∗ Φ #e`), so such a closure has no
   `redirLastOk`; a `nil` `CheckRedirect` (the default ten hops) has none either (a call of `nil` panics, and a WP
   cannot reach `Φ #e` from it). A `3xx` without `Location` returns before the closure is called. Failed.
2. **An unparsable `Location`**: an error (`*url.Error`), response closed, not returned (measured). The error arm.
   Failed.
3. **The deadline context** (`roundTripperOk`'s `RoundTrip` asks a `*cancelCtx` child of `Background()`,
   `reqCtxBg`; `setRequestCancel` with a `*Transport` gives a `*timerCtx` child of it, `client.go:358-375`): the
   refuted shape (`notes/roundtripper-ctx-refuted.md`) was a context whose `Value` panics or carries a
   `*ClientTrace`, and a done context's own error coming back; Go's `WithDeadline(Background(), d)` has neither, and
   its error comes back wrapped in a `*url.Error` (measured), for which the spec claims only `errStrOk`, not `netErr`.
   Failed.
4. **The `cancelTimerBody` wrapper** (`client.go:302`, `991-1015`): its `Read` is the transport body's, its error
   replaced by a timeout error after the deadline (bytes stay a prefix, measured); its `Close` closes the inner body
   and stops the timer once (`sync.OnceFunc`), safe concurrently with a `Read` (as `respCloser` claims of the
   transport's body). Read after `Close` errs (measured). Failed.
5. **Over-long and truncated bodies**: the client reads a prefix of what the handler wrote (the server refuses
   bytes past `Content-Length`; an abort cuts), then an error or `EOF` (measured). `respRead_spec` claims only the
   prefix. Failed.
6. **Headers**: Go's client adds `User-Agent` and `Accept-Encoding: gzip` (Go's own keys, `reqHdrView`); no
   `Authorization` (the URL has no userinfo: `urlHostOk`'s hosts have no `@`), no `Referer` (only on a redirect
   hop), no `Cookie` (`Jar` nil in `clientAt`). The `gzip` transparency is excluded by `respHdrsOk`
   (`Content-Encoding` in `respNoKeys`, as for `RoundTrip`). Failed.
7. **The path the handler sees** (`getReq`'s `path` vs `r.URL.Path`): 265 paths, every one the handler's or a
   `url.Parse` failure (an error, which the spec allows). Failed.
8. **The address dialed** (`R.host = a` vs the `Transport`'s `canonicalAddr`, which adds `:80` to a portless host):
   only `netAddrLit` addresses (`127.d.d.d:p`) are ever set (`httpProtoAtG` from program start's `addrUnset`), so
   `httpProtoAt a P` holds only of an explicit-port literal, which the `Transport` dials as is; no proxy for it
   (`proxyOk`). Inherited from `roundTripperOk`. Failed.
9. **A response with a nil `Body`, a `nil` response with a `nil` error, a response *and* an error**: `send`
   replaces a nil body (`client.go:285-300`), turns a nil response into an error; the `3xx`-and-error path needs a
   closure `redirLastOk` excludes (1). The post claims nothing of `resp` on an error. Failed.
10. **Panics in `Get`**: nil client (excluded: field points-tos), nil `Transport` (`clientAt`'s `rt` is
    `roundTripperOk`, of dynamic type `*Transport`; only `NewRoundTripper`'s axiom makes one, and a nil
    `*Transport` cannot meet `RoundTrip`'s WP), `knownRoundTripperImpl`'s `alternateRoundTripper` (an atomic load of
    `altProto`, nil for `http`). A huge `Timeout`: `time.Add` past the range gives a past deadline, an error. No
    panic path found. Failed.
11. **Concurrent `Get`s on one client** (the pre is persistent): `Client` is safe for concurrent use; `Get` only
    reads its fields. Failed.
12. **A replayed `GET`** (one `Get`, two handler runs, `Request.isReplayable`): `γk` is existential and the post is
    persistent knowledge of some `w`; no ticket is promised. Failed.
13. **The server's own answers** (a path over `MaxHeaderBytes`: `431`): `□ ∃ w, resp R γk 431 w` holds by `srvOk`
    (T4's `srvAnswers`). Failed.
14. **Cross-world**: no entailment; `clientAt` is points-to cells and the spec a triple, with no pure equation of an
    opaque function in a conclusion. Not applicable.

## Caveats

* **C1 (T0).** `redirLastOk` names `_root_.Perennial.net.http.ErrUseLastResponse`, a `[[skip]]` variable today:
  the text elaborates only after T0 moves it to `translate` (checked with a stand-in name).
* **C2 (how a program gets `clientAt`).** `http.Client` is an axiomatized struct; `getClusterFromRemotePeers`
  allocates `&http.Client{...}` (a `GoAlloc` of a `CompositeLiteral`). Whether Perennial splits that allocation
  into `structFieldRef` points-tos was not checked; if not, a law of the literal is further trusted text (the lead's
  P4).
* **C3 (inherited).** Everything `RoundTrip` claims of a response (prefix bodies, `srvView`, `respCloser`, the
  address model, the proxy) is `roundTripperOk`'s trust, re-asserted here for the deadline context; this review
  re-measured it for the one client shape, not for every `roundTripperOk`.
* **C4.** The spec says nothing about `resp` on an error (Go returns `nil`); a consumer must not read it.
* **C5 (2026-12-28).** `reqRest` states that the request's URL has no user or fragment (`zp3-ax-url/2026-12-28`), so the round tripper's premise
  asks less, and the axiom holds only because no redirect is followed (`redirLastOk cr`): `leasehttp-clientdo.md`, "The round
  tripper's premise once `reqRest` states the URL".
