/-
`cc.updateConnectionError(err)` (grpc's `clientconn.go`): records `err` as the last connection error,
under `cc.lceMu` (`grpcConnCore`'s lock, `InvDial.lean`). Returns.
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
abbrev grpc.ClientConn.updateConnectionError.spec : Prop :=
  ∀ (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) (err : GoInterface),
  {{ grpcConnCore conn γ addrs ics dopts Ok }}
    (App (Val (conn @!! go.GoType.PointerType google_golang_org.grpc.ClientConn.ty @!! go!"updateConnectionError")) (Val #err))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
