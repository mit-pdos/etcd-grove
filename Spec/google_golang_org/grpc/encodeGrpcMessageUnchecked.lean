/-
`encodeGrpcMessageUnchecked(msg)` (the grpc model's `model_http_util.go`, grpc-go's `http_util.go`):
the slow path of `encodeGrpcMessage`, which percent-encodes each rune `utf8.DecodeRuneInString` reads
into a `strings.Builder`. Lean-first (#81 group S, 2026-12-03: the server's `grpc-message` header).
Proved in `Proof/google_golang_org/grpc/encodeGrpcMessageUnchecked.lean`.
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

/-- `encodeGrpcMessageUnchecked(msg)` returns `grpcHdr.grpcMsgEnc msg`: `msg` with its invalid
UTF-8 replaced by U+FFFD, each byte but printable ASCII other than `%` written `%XX`. -/
abbrev grpc.encodeGrpcMessageUnchecked.spec : Prop :=
  ∀ (msg : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc }}
    (App (Val (@! google_golang_org.grpc.encodeGrpcMessageUnchecked)) (Val #msg))
  {{ RET #(grpcHdr.grpcMsgEnc msg); True }}

end spec

end EtcdGrove
end Perennial
