/-
`s.Read(n)` (the grpc model's `model_transport.go`, the client side): the payload of the message whose
header `ReadMessageHeader` read, the pending message `pm` (`pending`, `havePending`, the receive
side's fields, which the caller holds). If there is one (its payload then has `n` bytes, the premise): a
`mem.BufferSlice` of one `SliceBuffer` of its data, `nil`, and the pending message cleared.
Otherwise: a nil slice and `io.ErrUnexpectedEOF`'s value, the fields unchanged. (As
`serverTransportStream.Read`.)
A read that follows a refused message (`readUnread`: its bytes are not one message's payload) is outside
the premise; no proof makes it.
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
abbrev grpc.clientTransportStream.Read.spec : Prop :=
  ∀ (s : Loc) (n : w64) (pm : google_golang_org.grpc.recvMsg) (hp : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ pm ∗
      structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ hp ∗
      ⌜hp = true → pm.data'.len = n ∧ pm.err' = interface.nil⌝ }}
    (App (Val (s @!! go.GoType.PointerType google_golang_org.grpc.clientTransportStream.ty @!! go!"Read")) (Val #n))
  {{ (bs : GoSlice) (err : GoInterface), RET (PairV #bs #err);
      (⌜hp = true ∧ err = interface.nil⌝ ∗
        bs ↦* [GoInterface.ok (interface.mk google_golang_org.grpc.mem.SliceBuffer.ty #pm.data')] ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ (zero_val google_golang_org.grpc.recvMsg) ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ false) ∨
      (⌜hp = false ∧ bs = slice.nil ∧ err ≠ interface.nil⌝ ∗
        globalAddr io.ErrUnexpectedEOF ↦□ err ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"pending" s ↦ pm ∗
        structFieldRef google_golang_org.grpc.clientTransportStream go!"havePending" s ↦ hp) }}

end spec

end EtcdGrove
end Perennial
