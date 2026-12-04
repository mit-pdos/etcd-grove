/-
`(*wrapperspb.StringValue).PbModelClone()` (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`strValRoC`) merged into a new `StringValue{}`, which then holds exactly its content, owned
(`strValOwnC`). Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev StringValue.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : StrValC),
  {{ (⌜l = null⌝ ∨ strValRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType wrapperspb.StringValue.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType wrapperspb.StringValue.ty) #l'⌝ ∗
        strValOwnC l' c }}

end spec

end EtcdGrove
end Perennial
