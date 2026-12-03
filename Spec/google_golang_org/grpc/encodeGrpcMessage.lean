/-
`encodeGrpcMessage(msg)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`): the
`grpc-message` header's value of a status message, percent-encoded, with invalid UTF-8 replaced by
U+FFFD; `msg` itself when every byte is printable ASCII other than `%`. Lean-first (#81 group S,
2026-12-03: the server's error path, `writeEarlyAbort`, `WriteStatus`). Proved in
`Proof/google_golang_org/grpc/encodeGrpcMessage.lean`.
-/
module

public import Proof.google_golang_org.grpc.HeaderFields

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

/-- `encodeGrpcMessage(msg)` returns `grpcHdr.grpcMsgEnc msg`: `msg` with its invalid UTF-8
replaced by U+FFFD, each byte but printable ASCII other than `%` written `%XX` (upper-case hex). -/
abbrev grpc.encodeGrpcMessage.spec : Prop :=
  ∀ (msg : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.encodeGrpcMessage)) (Val #msg))
  {{ RET #(grpcHdr.grpcMsgEnc msg); True }}

end spec

end EtcdGrove
end Perennial
