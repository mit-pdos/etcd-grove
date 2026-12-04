/-
`cc.onCallEnd()` (the grpc model's `model_clientconn.go`, idle.Manager.OnCallEnd; the `OnFinish` call
option `newClientStream` adds): under `cc.mu`, one active call less; when none is left, and the model so
chooses (`modelChoose`), `enterIdleMode`. Lean-first (#81 group C).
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

/-- **`conn.onCallEnd()`** on a connection at the names `γ` (`grpcConnCore`): returns. -/
abbrev grpc.ClientConn.onCallEnd.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop),
  {{ grpcConnCore conn γ addrs ics dopts Ok }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"onCallEnd")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
