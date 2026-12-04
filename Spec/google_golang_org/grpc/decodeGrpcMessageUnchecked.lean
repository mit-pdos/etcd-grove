/-
`decodeGrpcMessageUnchecked(msg)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): the slow
path of `decodeGrpcMessage`, which writes each byte of `msg` into a `strings.Builder`, a `%` followed by two
bytes that `strconv.ParseUint(_, 16, 8)` reads as the byte they denote. Lean-first (#81 group C, the
client's `operateHeaders`).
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

/-- `decodeGrpcMessageUnchecked(msg)` returns `grpcMsgDecode msg` (`InvGrpcWire.lean`). -/
abbrev grpc.decodeGrpcMessageUnchecked.spec : Prop :=
  ∀ (msg : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.decodeGrpcMessageUnchecked)) (Val #msg))
  {{ RET #(grpcMsgDecode msg); True }}

end spec

end EtcdGrove
end Perennial
