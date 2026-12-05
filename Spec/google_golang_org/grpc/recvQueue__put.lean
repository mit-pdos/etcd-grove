/-
`q.put(m)` (the grpc model's `model_transport.go`): appends `m` to the receive queue `q`
(`isRecvQueue q I`) and wakes its waiters (closes the signal channel and installs a fresh one). The
caller's update `U` turns the meaning of the items before into that of the items after (`I items`
into `I (items ++ [m])`), under the queue's lock.

`spec_q` (#81 stage A9, 2026-12-04): the same, the update also giving the caller `Q` back, which `put`
returns (a stream's reader keeps its count of the items it put in step with the items' meaning).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRecvQueue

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

/-- See the file header. -/
abbrev grpc.recvQueue.put.spec : Prop :=
  ∀ (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF) (m : google_golang_org.grpc.recvMsg),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ isRecvQueue q I ∗
      (∀ items, I items ={⊤}=∗ I (items ++ [m])) }}
    (App (Val (q @!! go.GoType.PointerType google_golang_org.grpc.recvQueue.ty @!! go!"put")) (Val #m))
  {{ RET #(); True }}

/-- See the file header. -/
abbrev grpc.recvQueue.put.spec_q : Prop :=
  ∀ (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF) (m : google_golang_org.grpc.recvMsg)
    (Q : IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ isRecvQueue q I ∗
      (∀ items, I items ={⊤}=∗ I (items ++ [m]) ∗ Q) }}
    (App (Val (q @!! go.GoType.PointerType google_golang_org.grpc.recvQueue.ty @!! go!"put")) (Val #m))
  {{ RET #(); Q }}

end spec

end EtcdGrove
end Perennial
