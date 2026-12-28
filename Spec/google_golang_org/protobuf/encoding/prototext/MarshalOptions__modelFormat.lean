/-
`prototext.MarshalOptions.modelFormat(m)`, the protobuf model's text dispatch (`models/protobuf-go/encoding/
prototext/model.go`), at a message of any dynamic type `T` whose method set has `PbModelText` (`go.typeSetContains`,
which `go_type_set` proves from the type's `Assumptions`) and options that do not change the text: what the
message's own method does (`P`, `Q`). Outside the premises the model is stuck.
-/
module

public import Proof.google_golang_org.protobuf.PkgInit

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
abbrev prototext.MarshalOptions.modelFormat.spec : Prop :=
  ∀ (o : google_golang_org.protobuf.encoding.prototext.MarshalOptions) (T : go.GoType) (v : val)
    (P : IProp GF) (Q : GoString → IProp GF),
  o.Multiline' = false → o.Indent' = go!"" → o.EmitASCII' = false → o.Resolver' = interface.nil →
  go.typeSetContains T google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true →
  ({{ P }} (App (Val #(methods T go!"PbModelText" v)) (Val #())) {{ (s : GoString), RET #s; Q s }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.encoding.prototext ∗ P }}
    (App (Val (o @!! google_golang_org.protobuf.encoding.prototext.MarshalOptions.ty @!! go!"modelFormat"))
      (Val #(interface.mkOk T v)))
  {{ (s : GoString), RET #s; Q s }}

end spec

end EtcdGrove
end Perennial
