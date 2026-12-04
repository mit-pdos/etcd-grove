/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelReset()` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements; `proto.Reset`): `*m = ProposerMessage_Proposal{}`, on an owned
message in any state. Lean-first.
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
abbrev QpxProposerMessage_Proposal.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ qpPmPropAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val raxos.replica.src.ProposerMessage_Proposal) }}

end spec

end EtcdGrove
end Perennial
