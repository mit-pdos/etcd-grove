/-
`(*raxos.replica.src.ProposerMessage_DecidedSlot).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, Decisions_DecidedSlot's files renamed, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `ProposerMessage_DecidedSlot` being decoded (`qpPmSlotDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`qpPmSlotMergeC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_DecidedSlot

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
abbrev QpxProposerMessage_DecidedSlot.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpPmSlotC) (src : Loc) (cs : QpPmSlotC),
  {{ qpPmSlotDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpPmSlotRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpPmSlotDecSt l (if src = null then c else qpPmSlotMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
