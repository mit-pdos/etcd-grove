/-
`cc.onCallBegin()` (the grpc model's `model_clientconn.go`, idle.Manager.OnCallBegin; `newClientStream`
calls it first): under `cc.mu`, `ErrClientConnClosing` on a closed connection, else one active call more;
then `exitIdleMode`, whose `errConnClosing` (the connection closed in between) becomes
`ErrClientConnClosing`, and whose other errors are dropped. Lean-first (#81 group C).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcDialOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **`conn.onCallBegin()`** on a connection at the names `γ` (`grpcConnCore`), whose addresses admit the
client preface (`ccDialOk`, for `exitIdleMode`'s eager dial): `nil`, or the value of `ErrClientConnClosing`
(grpc's package fact: a non-nil `*status.Error`). -/
abbrev grpc.ClientConn.onCallBegin.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop),
  {{ grpcConnCore conn γ addrs ics dopts Ok ∗ [∗list] a ∈ addrs, ccDialOk a }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!!
      go!"onCallBegin")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = interface.nil⌝ ∨
      globalAddr google_golang_org.grpc.ErrClientConnClosing ↦□ err }}

end spec

end EtcdGrove
end Perennial
