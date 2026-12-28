# The HTTP client request as its struct (axiom review, 2026-12-28)

**Changed definitions** (`Proof/net/http/Boundary.lean`): `reqRestRaw`, `reqCtx` and `reqStream`, opaque facts of a request's
location until now, are definitions over the `http.Request` struct. **Axiom retired:** `http.WithContext_implOk`, now a
theorem over Go's body. **Axioms whose meaning changes:** `http.NewRequest_implOk` claims more;
`transport.NewTimeoutTransport.implOk` and `leasehttp.ClientDo.implOk` ask more of the request they are given (the first also gives the
request back). `http.ClientGet_implOk` and `leasehttp.ClientDo.implOk` also claim more: they take the round tripper's triple as a premise,
so the request Go hands it must meet the new definition (attack 8). Their texts are unchanged but for the record `httpPredsLit`; every other
axiom stated with that record changes its row and not its meaning. Author's review, not yet approved.

**What stays opaque.** `reqSaysRaw h u b g n host path body`: a request with these `Host`, URL, `Body`, `GetBody` and
`ContentLength` is one for `path` at `host` with the bytes `body`. `reqSendRaw b g n K`: the exclusive right to send, once, the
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
6. *A request the program builds as a struct literal.* It can meet `reqRestRaw` only with the fields of a request `NewRequest`
   made, since only `NewRequest` gives `reqSaysRaw`; then net/http cannot tell it from that request.
7. *`Cancel` from another context.* `reqRestRaw` allows any context's `Done` channel, as the axiom did before. When it closes, Go
   returns `errRequestCanceled`, the error the request's own `Done` channel in `Cancel` can also give (`transport.go:777-783`).
8. *The request `Client.Get` and `Client.Do` hand to the round tripper.* `Do` with no timeout (`ClientDo`) hands over the caller's own
   request. `Get` builds one with `NewRequest`; with a timeout it hands over a fork whose `ctx` was set before the call
   (`client.go:261-264`, `:365-374`), with `Cancel` still `nil`, because the transport is an `*http.Transport`. Neither follows a redirect
   (`redirLastOk`), whose request would have a `Response` field that is not zero. Both requests have the shape, and nothing writes them later.

No counterexample found.
