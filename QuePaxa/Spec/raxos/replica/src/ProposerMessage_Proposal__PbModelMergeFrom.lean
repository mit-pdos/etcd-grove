/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements): a frozen `src` (or nil) merged into a
`ProposerMessage_Proposal` being decoded (`qpPmPropMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_Proposal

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
abbrev QpxProposerMessage_Proposal.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpPmPropC) (src : Loc) (cs : QpPmPropC),
  {{ qpPmPropDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpPmPropRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpPmPropDecSt l (if src = null then c else qpPmPropMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
