/-
`(*wrapperspb.StringValue).PbModelMergeFrom(src)` (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `StringValue` being decoded (`strValDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`strValMergeC`). Lean-first.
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
abbrev StringValue.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : StrValC) (src : Loc) (cs : StrValC),
  {{ strValDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ strValRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); strValDecSt l (if src = null then c else strValMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
