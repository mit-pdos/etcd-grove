# `http.HandleFunc_ok` (axiom review, 2026-12-04, #85 R4)

**Reviewed** (branch `i85-mux/2026-12-04`, off `i85-handlers/2026-12-04` @ `fe31b0c74d`): the draft
`HandleFunc_spec` (`/shared/tmp/zeldovich-coordinator/issue85/r4-draft.md`), to sit beside
`Handle_spec` and `mux_handlerOk_spec` (`Proof/net/http/Boundary.lean`), as the axiom
`http.HandleFunc_ok`. It is used by `etcdhttp.newPeerHandler` (`mux.HandleFunc("/", http.NotFound)`,
`mux.HandleFunc(versionPath, versionHandler(s, serveVersion))`):

    HandleFunc_spec : ∀ m regs pat (f : GoFunc),
      ⊢ {{ muxOwn m regs ∗ ⌜litPathPat pat ∧ f ≠ func.nil ∧ pat ∉ regs.map Prod.fst⌝ }}
          (m @!! *ServeMux @!! "HandleFunc") #pat #f
        {{ RET #(); muxOwn m (regs ++ [(pat, interface.mkOk HandlerFunc.ty #f)]) }}

Go: `net/http` of `GOTOOLCHAIN=go1.27.3`: `ServeMux.HandleFunc` (`server.go:2947-2953`),
`register`/`registerErr` (`:2975-3020`), `HandlerFunc.ServeHTTP` (`:2357`), the 1.21 mux's
`handleFunc`/`handle` (`servemux121.go:52-101`).

## Verdict

**Survives, with one correction of the text** (the draft's `func.t` is not a Lean name: Perennial's
function values are `GoFunc`, `Perennial/GooseLang/Lang.lean:380`, with `func.nil` its nil,
`:385`). No counterexample found. One **pre-existing** finding about `mux_handlerOk_spec` (not this
axiom), below.

## The claims, and the attacks

1. **No panic for a non-nil function at a fresh literal pattern.** Go: under the 1.22 mux,
   `register(pattern, HandlerFunc(handler))`; `registerErr` panics on `""` (excluded:
   `litPathPat` starts with `/`), a nil `Handler` (a `HandlerFunc` converted to `Handler` is never a
   nil interface), a nil `HandlerFunc` (`f == nil`: excluded by `f ≠ func.nil`, below), an
   unparsable pattern and a conflict (excluded by `litPathPat` and `pat ∉ regs`, the argument
   `Handle_spec` already rests on: `notes/axiom-review/http-handle.md`). Under
   `GODEBUG=httpmuxgo121=1`, `handleFunc` panics on a nil function, then `handle` on `""`, a nil
   handler or an exact duplicate key: the same exclusions. Test (2): no panic in either mode.
2. **`f ≠ func.nil` is Go's nil.** The model's function equality with nil is
   `go_op_go_equals_func_nil_{l,r}` (`Perennial/Golang/Defn/PostLang.lean:295-298`): `f == nil` iff
   `f = func.nil`, and the zero value of a function type is `func.nil` (`ZeroVal GoFunc`). So the
   functions Go's `f == nil` refuses are exactly the excluded one. A real function value
   (`#(functions F [])` of `FuncUnfold F [] F.impl`, a closure's `RecV`) is a `RecV` whose body is not
   `Val Poison`, so a caller can discharge the premise. Test (1): a nil function panics in both modes.
3. **The registration is `Handler(HandlerFunc(f))`.** Go stores the interface value of dynamic type
   `HandlerFunc` and value `f`; `m.Handler(r)` returns a `HandlerFunc` (test (3)). The post's
   `interface.mkOk HandlerFunc.ty #f` is that value (`HandlerFunc.ty` is
   `Named "net/http.HandlerFunc" []`, `Code/net/http.lean:434`).
4. **Dispatch of a `HandlerFunc` entry through `mux_handlerOk_spec`.** The axiom's `handlerFor`
   premise of the entry is a WP of `methods HandlerFunc.ty "ServeHTTP" #f`, which
   `HandlerFunc.TypeAssumptions.ServeHTTP_unfold` gives as the **translated**
   `HandlerFunc.ServeHTTP.impl` (`f(w, r)`, `Code/net/http.lean:1948`): a caller proves it by running
   `f`, nothing trusted. Go's mux calls `h.ServeHTTP(w, r)` on the stored value (`server.go:2923`), so
   the same; test (2): `/a`'s function runs (`called=1`, status `299`), `NotFound` at `/` answers
   `404 "404 page not found\n"`.
5. **`Handle` vs `HandleFunc`.** `Handle_spec` refuses a `HandlerFunc` (`handlerRegOk`) because it
   cannot tell a nil one; `HandleFunc_spec` admits only a non-nil one, so the asymmetry is harmless.
   A pattern registered by one and then the other panics in Go (test (4), both modes) and is excluded
   by the shared `pat ∉ regs.map Prod.fst`. Distinct literal patterns `/x`, `/x/`, `/` by `HandleFunc`:
   no panic (test (5)). No lemma or spec assumes the entries of `muxOwn` satisfy `handlerRegOk`
   (grep: only `Handle_spec`, `probing.NewHandler`'s post, `TransportHandler`).
6. **No `isPkgInit` premise** (Go reads `use121`): the same as `Handle_spec`, whose review accepted it;
   both modes behave as claimed (above).
7. **Interface comparison.** A `Handler` holding a `HandlerFunc` is not comparable (Go panics
   comparing two of them); `newPeerHandler` compares handlers only with `nil`, which does not panic, and
   the mux compares none. Not this axiom's concern: the model's interface equality decides it.

Not tried: a Lean proof of anything (no counterexample to build); `DefaultServeMux`'s
package-level `http.HandleFunc` (not in the statement).

## Evidence

`examples/axiomcx/httphandlefunc/httphandlefunc_test.go` (`go test ./axiomcx/httphandlefunc/ -run
TestModes -count=1 -v`, go1.27.3; each case in a child process with and without
`GODEBUG=httpmuxgo121=1`):

    GODEBUG="":
      nil f: panic="http: nil handler"
      non-nil f: panic=""
      dispatch /a: called=1 code=299
      dispatch /b (NotFound at /): code=404 body="404 page not found\n"
      Handler(/a): pattern="/a" dynamic type HandlerFunc=true
      HandleFunc then Handle same pat: panic="pattern \"/x\" ... conflicts with pattern \"/x\" ..."
      Handle then HandleFunc same pat: panic="pattern \"/x\" ... conflicts with pattern \"/x\" ..."
      /x and /x/ and /: panic=""
      redirect /x -> /x/: code=307
    GODEBUG="httpmuxgo121=1":
      (the same, but) HandleFunc then Handle same pat: panic="http: multiple registrations for /x"
      Handle then HandleFunc same pat: panic="http: multiple registrations for /x"
      redirect /x -> /x/: code=301

## Pre-existing finding: `mux_handlerOk_spec` under `GODEBUG=httpmuxgo121=1`

`mux_handlerOk_spec` requires the protocol to admit `404` and `307` for a request routed nowhere, and
its docstring says "Go 1.27 redirects with `307`". Under `GODEBUG=httpmuxgo121=1` the mux redirects
with **`301`** (`servemux121.go:112,126,132`; test (6) above), a status the premise does
not put in the protocol, and it routes by the 1.21 rules (host patterns, `muxRoute`'s cleaning). So the
axiom is false of a process run with that setting: `RoundTrip` could then return a `301` no `resp`
admits. The `Net/` part's interim review fixed the same gap with a `use121 ↦□ false` premise tied to
the environment (`notes/axiom-review/net-http-interim.md`, finding 2); the main tree has neither the
premise nor an environment assumption naming `GODEBUG`. Not exploited by any etcd path here (etcd sets
no `GODEBUG`; its `go.mod` has no `godebug` directive), but the top-level statements do not exclude
the environment. Proposed (not applied): the same premise as `Net/`'s, or `301` added to the
no-route statuses. Reported to the #85 lead.

**Closed (#85 part B, 2026-12-04, approved by Upamanyu, #85 7401319480):** `mux_handlerOk_spec` and
`HandleFunc_spec` take the hypothesis `net.http.godebugHttpmuxgo121 ≠ go!"1"` (the opaque setting,
`Proof/net/http/Boundary.lean`), threaded to the single-process top-level statements as an initial-state
assumption of the launch beside `Hfips` (`notes/specs-only/ledger.md`).
