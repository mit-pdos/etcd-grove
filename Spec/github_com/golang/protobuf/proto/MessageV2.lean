/-
github.com/golang/protobuf v1.5.4's `proto.MessageV2(m)` of a message that is a v2 message (its dynamic type
implements `protoreflect.ProtoMessage`, as every generated message's pointer type does): `m` itself. Translated
with its body from the model (`models/golang-protobuf/proto/proto.go`: v1.5.4 calls
`protoimpl.X.ProtoMessageV2Of(m)`, which returns such an `m` as is, protobuf-go v1.36.12
`internal/impl/api_export.go:127`; the model's other case, a v1-only message, is stuck). Users: v1's `Merge`
(#101 item 7, the client's `GetStreamToGetResponse`). Lean-first.
-/
module

public import Proof.github_com.golang.protobuf.proto.Base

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

/-- See the file header. -/
abbrev proto.MessageV2.spec : Prop :=
  ∀ (t : go.GoType) (v : val),
  go.typeSetContains t google_golang_org.protobuf.reflect.protoreflect.ProtoMessage.ty = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.golang.protobuf.proto }}
    (App (Val (@! github_com.golang.protobuf.proto.MessageV2)) (Val #(interface.mkOk t v)))
  {{ RET #(interface.mkOk t v); True }}

end spec

end EtcdGrove
end Perennial
