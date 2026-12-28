# `http.Serve_implOk` over a listener that another thread may close

#102 item 6, 2026-12-24. `Serve_implOk` (`Proof/net/http/AxiomsCore.lean`) takes the right to serve the listener once
(`httpListenerServe`) in place of the listener's exclusive state, so that another thread may close the listener before or
during the call. It claims nothing of any other use: no other thread accepts from the listener, and it is served once.
Direction and sealed text approved by coordinator-E, with conditions (#102 8024460968, 8025075765). Go: go1.27.3.

## For a reader of the trust base

**The axiom's soundness depends on the seal of `Proof/net/ListenerServe.lean`, which the kernel does not check: it is
enforced by `etc/import-all-check.py` in `etc/gates.sh` (and CI).** So that script, `etc/lean_header.py`, which it reads
imports with, and the lines of `etc/import-all.txt` about `ListenerServe` are trusted for this axiom.

What would go wrong: a proof that sees the bodies of `netListenerServe` can allocate the listener's invariant itself, keep
it (it is persistent), build the right to serve by hand, and accept through the invariant beside `Serve`. A program of
that shape panics: with 2^20 goroutines blocked in `l.Accept()`, `http.Serve(l, h)`'s own `Accept` is one too many
(`internal/poll/fd_mutex.go:149-160`). The goroutines alone do not panic.

## The independent review (axiom skill, 2026-12-24)

| text | verdict |
|---|---|
| `f1b08324ab9`, definitions exposed | **unsound**: the program above, run in Go. In Lean, the key step was proved: from the listener, the right to serve together with safe `Accept`s of it without limit. The whole program was not proved as one triple |
| `19c917ea8e6`, the definitions sealed (the text here, but for docstrings) | **sound with caveats**: no refuting program found; the seal is a convention, and the script then missed `import all` of an allowed file and unusual spellings of an import |

What failed against the sealed text: two `Serve`s of one listener (`netListenerServe_excl`), `Close` before, during and after
the call and from many threads, listening again at the address, lending the right to serve to acceptors, wildcard
addresses, handlers running after the close, and the thread and stock bounds. The laws exported by the two files that see
inside the seal give no access to `netLis`.

True but left out of the postcondition: the error is not nil, and the listener is closed when `Serve` returns.

## The check since then

The reviewer wrote these changes. Session etcd-grove-d4's coordinator, who did not, then read the parser and the checker and
tried 13 more hostile headers: each hidden import was reported, rejected, or left after the header, where no import can stand.

- Imports are parsed by Lean's grammar (`etc/lean_header.py`), not matched as text; what cannot be parsed is a violation.
- Chains of `import all` are followed for every sealed module, as `importModulesCore` does. A file without the `module`
  header, a symbolic link and a sealed module that has no file are violations.
- The self-test runs before every check. `etc/lean-header-compare.py` compares the parser with the compiler's and Lake's on
  every file of the tree and its packages and on random headers (needs Lean; by hand, after a Lean bump).

What it does not see: a public law, in a file allowed inside the seal, that gives `netLis` away. That is for the review of
changes to `ListenerServe.lean`, `ListenerServeClose.lean` and `http/WitSrv.lean`.

## The witness never calls the handler

`Serve_implOk_witness` (`Proof/net/http/WitSrv.lean`) shows that the axiom's statement has a model: a `Serve` that returns the
closed listener's `Accept` error at once. It is no evidence about accepting, handling a request, or a close during the call;
that evidence is the reading of Go and `examples/axiomcx/httpserveclose`.

A run in which a connection arrives and the handler runs before the close is not cheap, so it is not done:
- the reading shared by the server's witnesses makes a handed-over request impossible (`reqAt` holds `srvHanded`, read
  `False`), and eleven of them rely on such readings. Another reading would need real models of the response writer, the body
  and the request's context;
- even with a reading of its own, `Serve` may call the handler only with the protocol's fact `□ (H.proto a).req R γk`, for
  any `H`. It can come only from the connection, through `httpCliP`/`httpSrvP`, which are opaque and stay so in the reading.
  They would have to be defined as protocols that carry encoded requests, with a model that parses them.

`Net/` has the real thing: its proved `Server.Serve` (`Net/Proof/net/http/Server__Serve.lean`) accepts and runs handlers.

## Follow-up (recorded, not planned now)

**A kernel-level alternative to the seal**: a resource of the net model that permits `Close` but not `Accept` (a fraction of
`netLis`, or a separate capability to close). `Serve` would own what `Accept` needs, a closer only the other part, and
no proof could rebuild the first from the second, whatever it unfolds. The seal would then carry no soundness.
