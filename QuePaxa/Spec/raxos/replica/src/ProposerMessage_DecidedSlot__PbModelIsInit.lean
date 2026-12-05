/-
`(*raxos.replica.src.ProposerMessage_DecidedSlot).PbModelIsInit()` (#37 S4 QuePaxa, 2026-12-04, Decisions_DecidedSlot's files renamed, by the S4.1 recipe): `true` (a proto3 message has no required
field). Lean-first.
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
abbrev QpxProposerMessage_DecidedSlot.PbModelIsInit.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_DecidedSlot.ty @!! go!"PbModelIsInit")) (Val #()))
  {{ RET #true; True }}

end spec

end EtcdGrove
end Perennial
