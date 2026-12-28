/-
**`(*http.Server).Serve` over a listener that never delivers a connection** (approved, #102, 2026-12-25, comment 8063459180; real start-up,
2026-12-25; `/shared/tmp/ps2/p2-su-lisnone/request.md`). Its statement, `ServerServe_noConnSpecOf`, is a
hypothesis of `embed.serveCtx.serve`'s proof, which `embed.ServeClientsLaws.holds` discharges with the axiom (p2-serveclients, 2026-12-28): the
etcd results that go through `Stage1.etcdMain_linked` rest on it.

etcd's `embed` serves gRPC and HTTP/1 on one port through cmux (`server/embed/serve.go`): `srv.Serve(m.Match(cmux.HTTP1()))`
beside `gs.Serve(m.Match(cmux.HTTP2()))`. If every client of the port speaks HTTP/2, no matcher of the first listener ever
matches (`cmux.HTTP1.spec`), so its `Serve` never has a connection. `ServerServe_implOk` still asks for an HTTP protocol
of an address (`P.namesOnlyOk`: one that admits requests) and for a proof of the whole handler.
-/
module

public import Proof.net.http.Preds
public import TrustedCode.net.http

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`(*http.Server).Serve(l)`** (`serve`: its body), **of a listener `l` that delivers no connection** (`lisServe` with
`False`: `Accept` fails, or does not return): a server of a configuration as `httpSrvCfgOk` says, not served yet, may be
served on it whatever its handler is (`nil` too), and with no protocol of any address. Its error log is set, so (`httpSrvCfgOk`) it is
one that discards, as `embed`'s is (`serve.go`, `defaultLog.New(io.Discard, ...)`). -/
def ServerServe_noConnSpecOf (serve : val) : Prop :=
  ∀ (s : Loc) (sv : _root_.Perennial.net.http.Server) (l : GoInterface),
    ⊢ {{ s ↦ sv ∗ httpSrvCfgOk (GF := GF) sv ∗ ⌜sv.ErrorLog' ≠ null⌝ ∗
          lisServe l (fun _ => iprop(False)) }}
        (App (App (Val serve) (Val #s)) (Val #l))
      {{ (err : GoInterface), RET #err; True }}

/-- **`(*http.Server).Serve(l)`** (go1.27.3 `net/http/server.go:3529`) **of a listener that delivers
no connection**: it does not panic. What the triple does not say: that it normally blocks until the listener is closed (the
triple is of partial correctness), and that the error it then returns is not nil. `Accept` may also fail for
good with no close (the mux stops); the postcondition holds then too. It says nothing of handlers.

What it runs then, all of it: the assertion that `l` is no `http2ExternalServerConfig` (`lisServe`: no method `ServeConnFunc`);
the test hook (`nil` outside net/http's tests); `setupHTTP2_Serve`, which with no `TLSConfig`, `Protocols` or `TLSNextProto`
(`httpSrvCfgOk`) either configures HTTP/2, which cannot fail for the empty TLS configuration it makes, or under
`GODEBUG=http2server=0` does nothing; `trackListener`, on a map and a wait group of the server's own; `context.WithValue`; then
`l.Accept()`, one call at a time. An error that is temporary is logged (`ErrorLog`: one that discards, so nothing is written) and retried after
a sleep; another is returned, after `l.Close()`. No line reads `Handler`: `serverHandler.ServeHTTP` does, on a connection's
goroutine. `BaseContext` and `ConnContext` are `nil`. `l.Addr()` is not called.

`lisServe l (fun _ => False)` is what `cmux.cMux.Match.spec` gives for `cmux.HTTP1.spec`'s matcher, by `lisServe_mono`, for a port all of
whose clients write the HTTP/2 preface first: `Match` asks for `cmux.sentOk la P cmux.prefaceOk`. That premise follows from the
axiom `grpcCliPI_first`, and `cmux.HTTP1.spec` is proved (`cmux/HTTP1Linked.lean`). Like `ServerServe_implOk`, this rests on the seal of `lisServe` (no
other thread accepts from `l`: `etc/import-all-check.py`).

Why the error log must be set: with none, `Serve` logs a temporary error through the standard logger, and panics if that logger's writer
does (`log.SetOutput`, `log.Default().SetOutput`, `slog.SetDefault`, `zap.RedirectStdLog`). `ServerServe_implOk` allows it; this need not.

The server is `Serve`'s for good: nobody calls its `Shutdown` or `Close`. So this cannot serve a proof of etcd's shutdown, whose `stopServers`
calls `Shutdown` on this server (`embed/etcd.go:490`). net/http's package initialization is not a premise, as in `ServerServe_implOk`: Go initializes the package before
any package that can call this. -/
axiom ServerServe_noConn_implOk [_root_.Perennial.net.http.Assumptions] :
    ServerServe_noConnSpecOf (GF := GF) _root_.Perennial.net.http.Server.Serve.impl

/-- `ServerServe_noConn_implOk` of the method's table entry. It rests on the proposed axiom. -/
theorem ServerServe_noConn_ok [_root_.Perennial.net.http.Assumptions] (s : Loc)
    (sv : _root_.Perennial.net.http.Server) (l : GoInterface) :
    ⊢ {{ s ↦ sv ∗ httpSrvCfgOk (GF := GF) sv ∗ ⌜sv.ErrorLog' ≠ null⌝ ∗
          lisServe l (fun _ => iprop(False)) }}
        (App (Val (s @!! go.GoType.PointerType _root_.Perennial.net.http.Server.ty @!! go!"Serve")) (Val #l))
      {{ (err : GoInterface), RET #err; True }} := by
  iintro %Φ !> Hpre HΦ
  wp_method_call
  wp_apply (ServerServe_noConn_implOk s sv l) $$ [Hpre] as %err -
  · iexact Hpre
  iapply HΦ; itrivial

end spec

end http
end EtcdGrove
end Perennial
