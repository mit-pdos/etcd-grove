/-
`s.Context()` (the grpc model's `model_transport.go`): the stream's context field `ctx` (written once,
at the stream's creation), read at any fraction.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCliConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpc.clientTransportStream.Context.spec : Prop :=
  ∀ (s : Loc) (v : GoInterface) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"ctx" s ↦{dq} v }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!! go!"Context")) (Val #()))
  {{ RET #v; structFieldRef google_golang_org.grpc.clientTransportStream go!"ctx" s ↦{dq} v }}

end spec

end EtcdGrove
end Perennial
