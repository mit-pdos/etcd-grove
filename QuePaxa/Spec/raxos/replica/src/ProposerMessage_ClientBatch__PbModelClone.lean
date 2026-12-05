/-
`(*raxos.replica.src.ProposerMessage_ClientBatch).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`ProposerMessage_ClientBatch{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch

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
abbrev QpxProposerMessage_ClientBatch.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpPmBatchC),
  {{ (⌜l = null⌝ ∨ qpPmBatchRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty) #l'⌝ ∗
        qpPmBatchOwnC l' c }}

end spec

end EtcdGrove
end Perennial
