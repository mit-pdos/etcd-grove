/-
`(*grpc.Server).Serve(lis)` (item 4, the server start; per-type stage B, B1b, to phase 7 S2's interface,
2026-11-24: its body the trusted model `TrustedCode/google_golang_org/grpc.lean`, `Server.Serve.impl`,
proved over its leaves; since S2's interface a trust-boundary axiom over the right to serve a service
table, `grpcServeTok gs lis a Svc`, until S2 proves it over the model).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRun
public import Perennial.ProgramLogic.Bounds

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `gs.Serve(lis)`, with the right to serve `gs` on `lis` at `a` for `Svc` (`a` a valid address, or,
since 2026-12-01, a wildcard every address of which serves `Svc`: `grpcServeTok`'s two forms), returns
an error if it returns; every call it accepts runs on a goroutine of its own, as `Svc` says.

On a machine of at most `2 ^ 30` threads (`ThreadBoundLe GF (2 ^ 30)`, an instance binder inside the
body, so a hypothesis `wp_Serve : grpc.Server.Serve.spec` keeps its form and a caller supplies the
instance from its own bound): `Serve` adds to two `sync.WaitGroup`s, `serveWG` once per accepted
connection and `handlersWG` once per stream (`models/grpc/server.go`), whose counters stay below
`threadBound GF + 2` and `2 * threadBound GF` (F4, 2026-12-04: each `handlersWG` unit is backed by
the handler goroutine's top-level token, which the run contracts leave out of what they give a run,
`threadTokBelowTop`), and `WaitGroup.Add` needs the new counter below `2 ^ 31`: with no bound both
overflow (review r14; `notes/specs-only/ledger.md`, 2026-12-03 and 2026-12-04). (#94 pinS srvctx,
2026-12-16) Every context it hands a run or a stats handler is a `*valueCtx`, `*cancelCtx` or `*timerCtx`
(`grpcRunCtx`'s `grpcSrvCtxTy`, whose docstring has the grpc-go v1.84.0 evidence).
(2026-12-23, #91) It asks for grpc's package initialization, as `Invoke`'s and `NewStream`'s specs do: the body
reads the package's variables (`ErrServerStopped`). -/
abbrev grpc.Server.Serve.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcServeTok (GF := GF) gs lis a Svc }}
    (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis))
  {{ (err : GoInterface), RET #err; True }}

/-- **`gs.Serve(lis)`, and one `gs.Stop()` once it has returned** (2026-12-26, approved, #102 8088818225):
`grpc.Server.Serve.spec`, and when `Serve` has returned, with any result, one call of `gs.Stop()` by any thread
does not panic. It is stated on `Serve` because `Serve` takes the server for good: a triple of `Stop` alone has no
premise that tells a server `NewServer` built from a zero one, whose `Stop` panics.

Not claimed: a `Stop` before or beside `Serve`; `GracefulStop`; a second `Stop`; that `Stop` returns; that the
handlers have ended when it does (it does not wait for them without the option `WaitForHandlers`).

What grpc-go v1.84.0 does after `Serve` has returned (`server.go`, `stop`): no listener is left (`Serve` closed its own and
forgot it); it waits for the connections still in their handshake (`serveWG`), closes every connection, and waits until each
connection's goroutine has removed it. `models/grpc/server.go` does the same, without channelz and the server workers. -/
abbrev grpc.Server.Serve.specStop : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ grpcServeTok (GF := GF) gs lis a Svc }}
    (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Serve")) (Val #lis))
  {{ (err : GoInterface), RET #err;
      WP (App (Val (gs @!! go.GoType.PointerType google_golang_org.grpc.Server.ty @!! go!"Stop")) (Val #()))
        {{ v, ⌜v = #()⌝ }} }}

end spec

end EtcdGrove
end Perennial
