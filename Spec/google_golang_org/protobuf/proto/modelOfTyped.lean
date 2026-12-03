/-
`proto.modelOf(m)` (the protobuf model's dispatch, `models/protobuf-go/proto/model.go`) at a message of
any dynamic type `T` whose method set has `pbModelMessage`'s methods (`go.typeSetContains`, which a
type's `Assumptions` give `go_type_set`): the type assertion succeeds, so it returns `m` itself, as that
interface's value. `modelOfRecord`'s statement at any such type (#37 stage S3d, the `proto` axioms at
raftpb's types). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.InvProto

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
abbrev proto.modelOfTyped.spec : Prop :=
  ∀ (T : go.GoType) (v : val),
  go.typeSetContains T google_golang_org.protobuf.proto.pbModelMessage.ty = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
    (App (Val (@! google_golang_org.protobuf.proto.modelOf)) (Val #(interface.mkOk T v)))
  {{ RET #(interface.mkOk T v); True }}

end spec

end EtcdGrove
end Perennial
