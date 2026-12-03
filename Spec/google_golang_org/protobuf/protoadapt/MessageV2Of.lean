/-
`protoadapt.MessageV2Of` of a message type with the model's generated methods (#37, 2026-12-03): grpc's
`encoding/proto` codec converts a v1 message (`protoadapt.MessageV1`) to the v2 API with it
(`models/grpc/encoding/proto/proto.go`, `messageV2Of`). Over the model's body
(`models/protobuf-go/protoadapt/convert.go`): a message that is already a v2 message is returned as it is.
A theorem (`Proof/google_golang_org/protobuf/protoadapt/MessageV2Of.lean`). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.google_golang_org.protobuf.protoadapt.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`protoadapt.MessageV2Of(m)` of a `*T` whose type meets `PbCodecOk`**: returns `m` itself (the same
interface value, now of the v2 type `proto.Message`). No premise on the pointer (nil included: `m` is a
non-nil interface holding it) and no resource: the conversion reads nothing.

Against protobuf-go v1.36.12 (`protoadapt/convert.go:28`, `MessageV2Of` is `protoimpl.X.ProtoMessageV2Of`,
`internal/impl/api_export.go:127-135` through `protoMessageV2Of`, `:110-123`): a nil interface gives nil, a
`protoreflect.ProtoMessage` is returned as it is, and only a v1-only message is wrapped (the legacy path).
`PbCodecOk I`'s second conjunct (`*T` is in `proto.Message`'s type set) puts the argument in the middle
case. -/
abbrev protoadapt.MessageV2Of.spec : Prop :=
  ∀ (I : PbTypeC GF), PbCodecOk I → ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.protoadapt }}
    (App (Val (@! google_golang_org.protobuf.protoadapt.MessageV2Of))
      (Val #(interface.mkOk (go.GoType.PointerType I.data.ty) #l)))
  {{ RET #(interface.mkOk (go.GoType.PointerType I.data.ty) #l); True }}

end spec

end EtcdGrove
end Perennial
