/-
`s.Done()` (the grpc model's `model_transport.go`): the stream's `done` channel (written once, at the
stream's creation), read at any fraction.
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
abbrev grpc.clientTransportStream.Done.spec : Prop :=
  ∀ (s : Loc) (ch : GoChan) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"done" s ↦{dq} ch }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!! go!"Done")) (Val #()))
  {{ RET #ch; structFieldRef google_golang_org.grpc.clientTransportStream go!"done" s ↦{dq} ch }}

end spec

end EtcdGrove
end Perennial
