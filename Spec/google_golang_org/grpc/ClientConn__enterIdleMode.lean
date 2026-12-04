/-
`cc.enterIdleMode()` (the grpc model's `model_clientconn.go`, ClientConn.enterIdleMode; `onCallEnd`
calls it when no call is active and the model so chooses): under `cc.idleMu` and `cc.mu`, nothing on a
closed or idle connection or one with active calls; else the connection marked idle and its resolver
wrapper taken out, then the state `Idle` reported and the wrapper closed (`ccResolverWrapper.close`), so
that the next call's `exitIdleMode` builds a new one. Lean-first (#81 group C).
-/
module

public import Proof.google_golang_org.grpc.InvDial

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`conn.enterIdleMode()`** on a connection at the names `γ` (`grpcConnCore`): returns. -/
abbrev grpc.ClientConn.enterIdleMode.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop),
  {{ grpcConnCore conn γ addrs ics dopts Ok }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"enterIdleMode")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
