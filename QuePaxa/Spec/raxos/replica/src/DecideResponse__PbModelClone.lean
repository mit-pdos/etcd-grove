/-
`(*raxos.replica.src.DecideResponse).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`DecideResponse{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse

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
abbrev QpxDecideResponse.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpDecRespC),
  {{ (⌜l = null⌝ ∨ qpDecRespRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.DecideResponse.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.DecideResponse.ty) #l'⌝ ∗
        qpDecRespOwnC l' c }}

end spec

end EtcdGrove
end Perennial
