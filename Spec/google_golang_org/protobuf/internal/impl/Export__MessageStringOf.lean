/-
`(impl.Export).MessageStringOf(m)` (what every generated `String()` calls, on `protoimpl.X`): `prototext`'s `Format`
with no option, at a message of any dynamic type `T` with a text method: what the method does (`P`, `Q`).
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
abbrev impl.Export.MessageStringOf.spec : Prop :=
  ∀ (x : google_golang_org.protobuf.internal.impl.Export) (T : go.GoType) (v : val) (P : IProp GF) (Q : GoString → IProp GF),
  go.typeSetContains T google_golang_org.protobuf.encoding.prototext.pbModelText.ty = true →
  ({{ P }} (App (Val #(methods T go!"PbModelText" v)) (Val #())) {{ (s : GoString), RET #s; Q s }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.internal.impl ∗ P }}
    (App (Val (x @!! google_golang_org.protobuf.internal.impl.Export.ty @!! go!"MessageStringOf"))
      (Val #(interface.mkOk T v)))
  {{ (s : GoString), RET #s; Q s }}

end spec

end EtcdGrove
end Perennial
