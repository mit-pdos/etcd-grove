/-
`(*raxos.replica.src.ProposerMessage).PbModelMergeFrom(src)` (#37 S4 QuePaxa, pb37-h-qpx5): a frozen `src` (or nil) merged into a
`ProposerMessage` being decoded (`qpPmMergeC`: a present `Proposal` merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`; each `DecidedSlot` cloned and appended). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage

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
abbrev QpxProposerMessage.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpPmC) (src : Loc) (cs : QpPmC),
  {{ qpPmDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpPmRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpPmDecSt l (if src = null then c else qpPmMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
