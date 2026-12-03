/-
`cc.addStream(s)` (the grpc model's `model_clientconn.go`): registers the attempt's stream `s` in the
connection's open streams (`cc.streams`, under `cc.mu`: `connMuW`, `InvDial.lean`), with what the map
keeps of each, that it can be closed (`streamCloseOk s`, `ClientConn.Close`'s use); `true`. Or
`false` once the connection is closed (`grpcConnClosedRaw`).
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

/-- See the file header. -/
abbrev grpc.ClientConn.addStream.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) (s : Loc),
  {{ grpcConnCore conn γ addrs ics dopts Ok ∗ streamCloseOk s }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"addStream")) (Val #s))
  {{ (b : Bool), RET #b; ⌜b = true⌝ ∨ (⌜b = false⌝ ∗ grpcConnClosedRaw conn) }}

end spec

end EtcdGrove
end Perennial
