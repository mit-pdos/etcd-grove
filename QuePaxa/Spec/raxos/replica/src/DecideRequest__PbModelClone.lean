/-
`(*raxos.replica.src.DecideRequest).PbModelClone()` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`qpDecReqRoC`) merged into a new `DecideRequest{}`, which then holds exactly its content, owned
(`qpDecReqOwnC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideRequest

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
abbrev QpxDecideRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : QpDecReqC),
  {{ (⌜l = null⌝ ∨ qpDecReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.DecideRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raxos.replica.src.DecideRequest.ty) #l'⌝ ∗
        qpDecReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
