/-
`(*raxos.replica.src.RecorderResponse_Proposal).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `RecorderResponse_Proposal` being decoded (`qpRrPropDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`qpRrPropMergeC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_Proposal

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
abbrev QpxRecorderResponse_Proposal.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpRrPropC) (src : Loc) (cs : QpRrPropC),
  {{ qpRrPropDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpRrPropRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpRrPropDecSt l (if src = null then c else qpRrPropMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
