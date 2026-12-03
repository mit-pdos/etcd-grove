/-
`newRecvQueue()` (the grpc model's `model_transport.go`): a fresh receive queue, empty, whose items
mean `I` (`isRecvQueue`, `Proof/google_golang_org/grpc/InvGrpcRecvQueue.lean`), given `I []`.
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
abbrev grpc.newRecvQueue.spec : Prop :=
  ∀ (I : List google_golang_org.grpc.recvMsg → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ I [] }}
    (App (Val (@! google_golang_org.grpc.newRecvQueue)) (Val #()))
  {{ (q : Loc), RET #q; isRecvQueue q I }}

end spec

end EtcdGrove
end Perennial
