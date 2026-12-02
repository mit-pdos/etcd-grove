/-
`q.take()` (the grpc model's `model_transport.go`) on the receive queue `q` (`isRecvQueue q I`): its
first item `m` and `true`, removing it unless it is the stream's end (`m.err` not `nil`, which stays
for every later read), with the caller's update `U` run on the items under the lock (`Q m`); or, on
an empty queue, a zero item, `false` and the current signal channel (`recvSignal`, closed by the next
`put`), the update given back.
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

/-- The items after `take` removed `m` (or kept it, the stream's end). -/
def recvTakeRest (m : google_golang_org.grpc.recvMsg) (items : List google_golang_org.grpc.recvMsg) :
    List google_golang_org.grpc.recvMsg :=
  if m.err' = interface.nil then items else m :: items

/-- See the file header. -/
abbrev grpc.recvQueue.take.spec : Prop :=
  ∀ (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF)
    (Q : google_golang_org.grpc.recvMsg → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ isRecvQueue q I ∗
      (∀ m items, I (m :: items) ={⊤}=∗ I (recvTakeRest m items) ∗ Q m) }}
    (App (Val (q @!! go.GoType.PointerType google_golang_org.grpc.recvQueue.ty @!! go!"take"))
      (Val #()))
  {{ (m : google_golang_org.grpc.recvMsg) (ok : Bool) (ch : GoChan), RET (PairV (PairV #m #ok) #ch);
      (⌜ok = true⌝ ∗ Q m) ∨
        (⌜ok = false⌝ ∗ recvSignal ch ∗
          (∀ m items, I (m :: items) ={⊤}=∗ I (recvTakeRest m items) ∗ Q m)) }}

end spec

end EtcdGrove
end Perennial
