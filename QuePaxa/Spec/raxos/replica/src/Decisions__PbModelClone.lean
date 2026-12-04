/-
`(*raxos.replica.src.Decisions).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe; `proto.Clone`): a frozen receiver merged into a new
`Decisions{}`, its sub-messages then frozen: the owned object holding exactly its content. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions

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
abbrev QpxDecisions.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpDecsC),
  {{ (⌜l = null⌝ ∨ qpDecsRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.Decisions.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.Decisions.ty) #l'⌝ ∗
        qpDecsOwnC l' c }}

end spec

end EtcdGrove
end Perennial
