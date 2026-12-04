/-
`(*raxos.replica.src.ProposerMessage_ClientBatch).PbModelReset()` (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe; `proto.Reset`): `*m = ProposerMessage_ClientBatch{}`, on an owned
message in any state. Lean-first.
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
abbrev QpxProposerMessage_ClientBatch.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ qpPmBatchAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val raxos.replica.src.ProposerMessage_ClientBatch) }}

end spec

end EtcdGrove
end Perennial
