# The HTTP client request as its struct (axiom review, 2026-12-28)

**Changed definitions** (`Proof/net/http/Boundary.lean`): `reqRestRaw`, `reqCtx` and `reqStream`, opaque facts of a request's
location until now, are definitions over the `http.Request` struct. **Axiom retired:** `http.WithContext_implOk`, now the
theorem `http.Request.WithContext.wp_proof` over Go's body. **Axioms whose meaning changes:** `http.NewRequest_implOk` claims more;
`transport.NewTimeoutTransport.implOk` and `leasehttp.ClientDo.implOk` ask more of the request they are given (the first also gives the
request back). `http.ClientGet_implOk` and `leasehttp.ClientDo.implOk` also claim more: they take the round tripper's triple as a premise,
so the request Go hands it must meet the new definition (attack 8). Their texts are unchanged but for the record `httpPredsLit`; every other
axiom stated with that record changes its row and not its meaning. Author's review, not yet approved.

**Corrected 2026-12-28.** The independent review of `e2fde29c478` (#102 8162884927) refuted that version: attack 6 below was
wrong. `reqSaysRaw` did not mention `Method`, so a program could take the parts of a `NewRequest` result, set `Method` to `""` in
a struct of its own, and prove `reqOwn` with the method `""`; Go sends that as `GET`, and a handler proved for the client's
method could panic. `reqSaysRaw` now covers `Method` too, and attack 6 is redone field by field.

**What stays opaque.** `reqSaysRaw m h u b g n host path body`: a request with these `Method`, `Host`, URL, `Body`, `GetBody`
and `ContentLength` sends the method `m`, for `path` at `host`, with the bytes `body`. `reqSendRaw b g n K`: the exclusive right to send, once, the
body those three fields hold. Opaque predicates: two where there were three.

**What `NewRequest_implOk` newly claims**, and why it is true (go1.27.3 `net/http/request.go:868-963`):

- the struct is a fresh allocation nobody writes again;
- `Method` is the argument, the protocol is HTTP/1.1, and every field that `reqShape` does not name is zero;
- `Cancel` is `nil`.

`examples/premisefix/httphost/reqshape_test.go`, `TestRequestShape`, checks every field by reflection, for seven kinds of body.

**Attacks tried.**

1. *Two executions, one struct value, different bytes* (the cross-world pattern). The struct holds pointers, so a pure fact
   `P v body` would give both bodies at once. `reqSaysRaw` and `reqSendRaw` are `IProp`s, facts of the heap they are made in.
   The only pure fact, `reqShape`, names no byte of the body.
2. *Two requests with the same struct value in one execution.* `Body` and `GetBody` are then the same pointers, so the bytes are the
   same; an empty body is `NoBody` for both. An empty fixed body and a stream both have `Body.bytes = []`; `reqSendRaw` keeps `K`.
3. *Send the original, then a `WithContext` copy.* The copy has the same body fields, so it needs the same `reqSendRaw`, which the
   send spent. `WithContext` itself takes it from the original.
4. *Change the `Header` map after the send.* The map's points-to is in `reqOwn`. `ClientDo` does not give it back. `RoundTrip` does, as
   before: on an error Go first waits for the write loop (`transport.go:2367-2374`), and on a response from these servers the header
   has been written.
5. *net/http writes the caller's struct.* `send` writes after `forkReq` (`client.go:238-263`); `setRequestCancel` returns at once
   without a deadline (`:359-361`) and otherwise gets the fork (`:261-264`); `transport.go:813-815`, `:836-838` copy. A cookie jar
   would write the header map (`:182-185`): `clientAt` has none. `TestSendLeavesRequest` reads the whole struct in another
   goroutine during `Do` and `RoundTrip`, under `-race`: no report; with a write added on purpose, a report.
6. *A request the program builds as a struct literal*, from parts of `NewRequest` results, with one field changed or two
   requests mixed. **This succeeded against the first version, by `Method`** (found by the independent review, not here). What
   ties each field now:

   | field | tied by |
   | --- | --- |
   | `Method` | `reqSaysRaw`'s `m`; `reqShape` makes it `R.meth`. `NewRequest_implOk` gives it for `GET` and `POST` only |
   | `URL` | `reqSaysRaw`'s `u`, the whole value the pointer leads to (read-only). Another pointer to an equal URL is the same request |
   | `Host` | `reqSaysRaw`'s `h` (Go sends it in the `Host` line, and dials `URL.Host`, which is in `u`) |
   | `Body`, `GetBody`, `ContentLength` | `reqSaysRaw`'s `b`, `g`, `n`. `reqSendRaw`'s are the same values: both are read-only points-tos of the request's fields (`reqOwnP_says`) |
   | `Header` | not in `reqSaysRaw`: the map is owned beside it (`hdrOwn hm R.hdr`, `hm` the field's value), and `R.hdr` is what it holds, whoever made the map |
   | `Cancel` | `nil`, or the `Done` channel of a context (`cancelFromDone`); it decides only whether the send fails (attack 7) |
   | `ctx` | free in `reqOwn`, as before. Each send asks a fact of the field itself (`reqCtx`: `reqCtxBg` for `RoundTrip`, `doReq`'s for `ClientDo`). The field is unexported: a literal has `nil`, for which there is no `reqCtx` |
   | `Proto`, `ProtoMajor`, `ProtoMinor` | fixed by `reqShape` |
   | `Close`, `TransferEncoding`, `Trailer` and the others | zero, by `reqShape` |

   *Mixtures*: A's `Method`, `URL` and `Host` with B's body fields need one `reqSaysRaw` over all six, and `NewRequest` gave one of
   A's six and one of B's. If the six values are equal to one of them, it is that request. Machine-checked
   (`Proof/net/http/WitCli.lean`): `reqOwnP_says` (for any predicates, `reqOwn` and `reqStream` give one `reqSaysRaw` of `R`'s
   method, host, path and body, and `reqSendRaw` of the same `b`, `g`, `n`), and `reqOwnP_interp_meth`, a consistency check under
   one interpretation (`httpPredsInterp`: there `reqOwn`'s method is `GET` or `POST`). That no proof reaches `reqOwn` with `""` from
   the axioms is reasoning, not checked in Lean: a proof cannot look inside the opaque predicates, so it would also be one under that
   interpretation, if every axiom naming them holds there. The four that speak of a client's request do (`NewRequest_implOk`,
   `ClientGet_implOk`, `leasehttp.ClientDo.implOk`, `transport.NewTimeoutTransport.implOk`: a witness theorem each, `WitCli.lean`,
   `WitClientGet.lean`, `WitTransport.lean`); nothing checks that no other axiom is missed. The guarantee for the real predicates is
   `reqOwnP_says`, with the fact that among the axioms only `NewRequest_implOk` produces a `reqSaysRaw`. In Go:
   `TestEmptyMethodIsGet`, `TestMixedRequest`.
7. *`Cancel` from another context.* `reqRestRaw` allows any context's `Done` channel, as the axiom did before. When it closes, Go
   returns `errRequestCanceled`, the error the request's own `Done` channel in `Cancel` can also give (`transport.go:777-783`).
8. *The request `Client.Get` and `Client.Do` hand to the round tripper.* `Do` with no timeout (`ClientDo`) hands over the caller's own
   request. `Get` builds one with `NewRequest`; with a timeout it hands over a fork whose `ctx` was set before the call
   (`client.go:261-264`, `:365-374`), with `Cancel` still `nil`, because the transport is an `*http.Transport`. Neither follows a redirect
   (`redirLastOk`), whose request would have a `Response` field that is not zero. Both requests have the shape, and nothing writes them later.
   *Its context is not one the premise's triple covers.* The triple asks `reqCtxBg`, a `*cancelCtx` child of `Background()`
   (`context.bgCancelChild`). `Get`'s request has `Background()` itself when `tmo` is 0 (`request.go:872-874`) and a `*timerCtx` child of it when `tmo > 0`
   (`client.go:373`, `context.go:626-658`; `TestGetContext`). So neither satisfies `bgCancelChild`, and `ClientGet_implOk` does not follow
   from the premise's triple: it is a claim about Go's `*http.Transport`, which the premise `ti.ty = *http.Transport` and `transportOk`
   make the real one. This is so on lean too, and `http-clientget.md`, attack 3, argues it from Go's code. Checked again: `RoundTrip` calls `Value`
   (`transport.go:614`), and at every key but `&cancelCtxKey` a `*timerCtx` answers with its embedded `cancelCtx`'s parent's `nil`
   (`context.go:442-447`, `:801-802`), so there is no trace hook; `WithDeadline` has no program cause (`:626-628`), so `Cause` is
   `DeadlineExceeded` or `Canceled` (`:289-307`, `:550-563`); `Client.do` wraps the error in a `*url.Error` (`client.go:745-752`), and
   the axiom claims only `errStrOk` of it, not `netErr`. `ClientDo`'s context is its caller's, by its own premises, also not `reqCtxBg`.

No other counterexample found.
