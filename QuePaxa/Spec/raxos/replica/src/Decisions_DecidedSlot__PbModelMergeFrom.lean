/-
`(*raxos.replica.src.Decisions_DecidedSlot).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, DecideRequest's files renamed, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `Decisions_DecidedSlot` being decoded (`qpDecSlotDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`qpDecSlotMergeC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlot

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
abbrev QpxDecisions_DecidedSlot.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpDecSlotC) (src : Loc) (cs : QpDecSlotC),
  {{ qpDecSlotDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpDecSlotRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions_DecidedSlot.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpDecSlotDecSt l (if src = null then c else qpDecSlotMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
