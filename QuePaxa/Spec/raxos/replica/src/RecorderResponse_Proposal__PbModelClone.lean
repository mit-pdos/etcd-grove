/-
`(*raxos.replica.src.RecorderResponse_Proposal).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`qpRrPropRoC`) merged into a new `RecorderResponse_Proposal{}`, which then holds exactly its content, owned
(`qpRrPropOwnC`). Lean-first.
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
abbrev QpxRecorderResponse_Proposal.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpRrPropC),
  {{ (⌜l = null⌝ ∨ qpRrPropRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty) #l'⌝ ∗
        qpRrPropOwnC l' c }}

end spec

end EtcdGrove
end Perennial
