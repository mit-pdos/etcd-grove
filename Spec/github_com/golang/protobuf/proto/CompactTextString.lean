/-
`proto.CompactTextString(m)` of github.com/golang/protobuf (its model, `models/golang-protobuf/proto/text_encode.go`), at a
message of any dynamic type `T` with a compact text method: what the method does (`P`, `Q`).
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
abbrev proto.CompactTextString.spec : Prop :=
  ∀ (T : go.GoType) (v : val) (P : IProp GF) (Q : GoString → IProp GF),
  go.typeSetContains T github_com.golang.protobuf.proto.pbModelCompactText.ty = true →
  ({{ P }} (App (Val #(methods T go!"PbModelCompactText" v)) (Val #())) {{ (s : GoString), RET #s; Q s }}) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.golang.protobuf.proto ∗ P }}
    (App (Val (@! github_com.golang.protobuf.proto.CompactTextString)) (Val #(interface.mkOk T v)))
  {{ (s : GoString), RET #s; Q s }}

end spec

end EtcdGrove
end Perennial
