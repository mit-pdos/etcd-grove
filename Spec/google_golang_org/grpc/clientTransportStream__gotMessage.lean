/-
`s.gotMessage(m, header)` (the grpc model's `model_transport.go`): the item `m` `ReadMessageHeader`
took from the receive queue. An end (`m.err` not nil): that error, nothing written. A message: its
5-byte header copied into `header` (of length 5), `m` the pending message (`pending`, `havePending`,
the receive side's fields, which the caller holds), `nil`.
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
abbrev grpc.clientTransportStream.gotMessage.spec : Prop :=
  ∀ (s : Loc) (m : google_golang_org.grpc.recvMsg) (hs : GoSlice) (h0 : List w8)
    (pm : google_golang_org.grpc.recvMsg) (hp : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ pm ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ hp ∗
      hs ↦* h0 ∗ ⌜h0.length = 5⌝ }}
    (App (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!! go!"gotMessage")) (Val #m)) (Val #hs))
  {{ (err : GoInterface), RET #err;
      (⌜m.err' = interface.nil ∧ err = interface.nil⌝ ∗ hs ↦* m.hdr'.arr ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ m ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ true) ∨
      (⌜m.err' ≠ interface.nil ∧ err = m.err'⌝ ∗ hs ↦* h0 ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ pm ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ hp) }}

end spec

end EtcdGrove
end Perennial
