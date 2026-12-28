/-
`prototext.MarshalOptions.Format(m)` of the protobuf model (`models/protobuf-go/encoding/prototext/encode.go`) at a
message of any dynamic type `T` with a text method: what the method does (`P`, `Q`), under `modelFormat`'s premises. A
`nil` pointer in the interface is the method's case (it returns `<nil>`).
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
abbrev prototext.MarshalOptions.Format.spec : Prop :=
  ∀ (o : google_golang_org.protobuf.encoding.prototext.MarshalOptions) (T : go.GoType) (v : val)
    (P : IProp GF) (Q : GoString → IProp GF),
  o.Multiline' = false → o.Indent' = go!"" → o.EmitASCII' = false → o.Resolver' = interface.nil →
  go.typeSetContains T google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true →
  ({{ P }} (App (Val #(methods T go!"PbModelText" v)) (Val #())) {{ (s : GoString), RET #s; Q s }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.encoding.prototext ∗ P }}
    (App (Val (o @!! google_golang_org.protobuf.encoding.prototext.MarshalOptions.ty @!! go!"Format"))
      (Val #(interface.mkOk T v)))
  {{ (s : GoString), RET #s; Q s }}

end spec

end EtcdGrove
end Perennial
