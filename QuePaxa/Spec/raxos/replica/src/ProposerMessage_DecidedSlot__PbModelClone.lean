/-
`(*raxos.replica.src.ProposerMessage_DecidedSlot).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, Decisions_DecidedSlot's files renamed, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`qpPmSlotRoC`) merged into a new `ProposerMessage_DecidedSlot{}`, which then holds exactly its content, owned
(`qpPmSlotOwnC`). Lean-first.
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
abbrev QpxProposerMessage_DecidedSlot.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpPmSlotC),
  {{ (⌜l = null⌝ ∨ qpPmSlotRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty) #l'⌝ ∗
        qpPmSlotOwnC l' c }}

end spec

end EtcdGrove
end Perennial
