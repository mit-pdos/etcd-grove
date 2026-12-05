/-
## `http.Serve(l, h)` (net/http's trust boundary: assumed)

Why true: `Serve` accepts connections on `l` and serves each on its own goroutine, reading
requests and calling `h.ServeHTTP` for each with a fresh `*response` (an `http.Flusher`) and the
request as read; a handler's panic is recovered (`conn.serve`'s deferred `recover`), the connection
dropped. By the closed world (`Api.lean`'s header) every request read on `l` was sent by a client
of the program through `RoundTrip` to a host whose protocol is `a`'s `P`, so the handler gets what
that client proved (and its ticket for a `onceOnly` request, which Go's client sends once). Each
handler run is lent the thread token of the goroutine it runs on (`servePre`'s `threadTok`) and
gives it back (`serveDone`): `go c.serve` per connection (`server.go:3604`), `go sc.runHandler` per
HTTP/2 stream, one run at a time per goroutine, and no wait group of the server counts them, so the
whole token is the run's, as the fork rule (`wp_fork_tok_body`) gives a forked goroutine its token.
`Serve` takes no token from its caller. It returns only with an error (the listener closed or
failed).

Changes: #85 S1 (2026-12-05, `notes/specs-only/ledger.md`, coordinator-E #85 7430189322) supersedes
round 1's F1 ("no token from nothing": the caller lent a pool `handlerPool p n` of its own tokens,
each run drawing one, on the premise that at most `n` handlers run at once). The pool was this
form when empty (`servePre` gives each run a token whatever `n` is), its premise is false of Go
for a caller-chosen `n` (net/http bounds no handler count), and no caller can fund the tokens a
caller-pays form needs (`notes/axiom-review/http-serve-threadtok.md`). Converges to the main tree's
`http.Serve_spec`.
-/
module

public import SpecPlan.Spec.net.http.Api

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Http

open Iris Iris.BI
open Classical

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Serves `h` on the listener bound at `a`**, whose protocol is `P`, each handler run on a goroutine of its own, lent that goroutine's thread token; returns only with an error. -/
def Serve.spec : Prop :=
  ∀ (l h : GoInterface) (a : GoString) (P : Proto GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ listenerAt l a ∗ protoAt a P ∗ handlerOk h P go!"/" }}
    (App (App (Val (@! _root_.Perennial.net.http.Serve)) (Val #l)) (Val #h))
  {{ (err : GoInterface), RET #err; errOk err }}

end spec
end Http
end EtcdGrove
end Perennial
