/-
`(*raxos.replica.src.ProposerMessage).PbModelReset()` (#37 S4 QuePaxa, pb37-h-qpx5; `proto.Reset`): `*m = ProposerMessage{}`, on an owned
message in any state. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage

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
abbrev QpxProposerMessage.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ qpPmAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val raxos.replica.src.ProposerMessage) }}

end spec

end EtcdGrove
end Perennial
