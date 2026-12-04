/-
`(*raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`qpPmSingleRoC`) merged into a new `ProposerMessage_ClientBatch_SingleMessage{}`, which then holds exactly its content, owned
(`qpPmSingleOwnC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessage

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
abbrev QpxProposerMessage_ClientBatch_SingleMessage.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpPmSingleC),
  {{ (⌜l = null⌝ ∨ qpPmSingleRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty) #l'⌝ ∗
        qpPmSingleOwnC l' c }}

end spec

end EtcdGrove
end Perennial
