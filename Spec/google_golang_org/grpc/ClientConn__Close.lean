/-
`(*grpc.ClientConn).Close()` (the grpc model's `clientconn.go`; grpc-trusted-T, T8, 2026-11-24; proved
since 2026-12-22, #102 item 12, `Proof/google_golang_org/grpc/ClientConn__Close.lean`: until then a
trust-boundary axiom): the gRPC driver's `close` section and clientv3's `Client.Close`. Lean-first (no
Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`conn.Close()`** on a dialed connection (`grpcConn`) returns, and the connection is closed for
good (`grpcConnClosed conn`, persistent): a call `invoke` makes on it from then on with a context that is
never done and carries no outgoing metadata fails at once with `codes.Canceled` (`grpcInvokerDone`, part
of `ClientConn.Invoke`'s attempt contract). Calls and
streams in flight may fail (their specs admit an error at every step). True of grpc-go v1.84 and the
model (`models/grpc/clientconn.go:633-658`): `Close` cancels `cc.ctx`, sets `cc.streams` (grpc-go:
`cc.conns`) to `nil`, closes the resolver wrapper (nil-safe, when idle) and the open streams, and
returns `nil`, or `ErrClientConnClosing` if already closed; nothing reopens it (`NewClient` alone makes
`cc.streams`; grpc-go: `cc.conns`, and `cc.ctx` stays cancelled), so a later call's first attempt
(`newAttemptLocked`, after its context's check) fails with `ErrClientConnClosing`,
`status.Error(codes.Canceled, …)`. The error is `nil`, or, on a connection closed before, the variable
`ErrClientConnClosing`'s value (#102 item 12, 2026-12-22, for `Client.Close`'s `ContextError`: what it is, a
`*status.Error` grpc's `status` accepts, is grpc's package fact `grpcInit`). -/
abbrev grpc.ClientConn.Close.spec : Prop :=
  ∀ (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
    (Ok : IProp GF → Prop),
  {{ grpcConn (GF := GF) conn addrs ics dopts Ok }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; grpcConnClosed conn ∗
      (⌜err = GoInterface.nil⌝ ∨
        globalAddr google_golang_org.grpc.ErrClientConnClosing ↦□ err) }}

end spec

end EtcdGrove
end Perennial
