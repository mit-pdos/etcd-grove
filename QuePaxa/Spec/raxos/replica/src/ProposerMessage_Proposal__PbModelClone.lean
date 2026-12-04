/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements; `proto.Clone`): a frozen receiver merged into a new
`ProposerMessage_Proposal{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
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
abbrev QpxProposerMessage_Proposal.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpPmPropC),
  {{ (⌜l = null⌝ ∨ qpPmPropRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty) #l'⌝ ∗
        qpPmPropOwnC l' c }}

end spec

end EtcdGrove
end Perennial
