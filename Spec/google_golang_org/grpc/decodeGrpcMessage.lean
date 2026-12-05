/-
`decodeGrpcMessage(msg)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): decodes a
`grpc-message` header's value, each `%` followed by two hexadecimal digits the byte they denote; the message
itself (no copy) when it has no `%` followed by two bytes, else `decodeGrpcMessageUnchecked`. Lean-first
(#81 group C, the client's `operateHeaders`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `decodeGrpcMessage(msg)` returns `grpcMsgDecode msg` (`InvGrpcWire.lean`). -/
abbrev grpc.decodeGrpcMessage.spec : Prop :=
  ∀ (msg : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.decodeGrpcMessage)) (Val #msg))
  {{ RET #(grpcMsgDecode msg); True }}

end spec

end EtcdGrove
end Perennial
