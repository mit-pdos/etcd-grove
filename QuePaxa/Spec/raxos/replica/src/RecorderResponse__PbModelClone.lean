/-
`(*raxos.replica.src.RecorderResponse).PbModelClone()` (#37 S4 QuePaxa, pb37-h-qpx3; `proto.Clone`): a frozen receiver merged into a new
`RecorderResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse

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
abbrev QpxRecorderResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpRrC),
  {{ (⌜l = null⌝ ∨ qpRrRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.RecorderResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.RecorderResponse.ty) #l'⌝ ∗
        qpRrOwnC l' c }}

end spec

end EtcdGrove
end Perennial
