/-
`(*raxos.replica.src.Empty).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `Empty` being decoded (`qpEmptyDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`qpEmptyMergeC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbEmpty

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxEmpty.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpEmptyC) (src : Loc) (cs : QpEmptyC),
  {{ qpEmptyDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpEmptyRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Empty.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpEmptyDecSt l (if src = null then c else qpEmptyMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
