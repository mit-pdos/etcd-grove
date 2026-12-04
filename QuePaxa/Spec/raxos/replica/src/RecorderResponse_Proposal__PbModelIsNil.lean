/-
`(*raxos.replica.src.RecorderResponse_Proposal).PbModelIsNil()` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe): whether the receiver is nil. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_Proposal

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
abbrev QpxRecorderResponse_Proposal.PbModelIsNil.spec : Prop :=
  ∀ (l : Loc),
  {{ (True : IProp GF) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelIsNil")) (Val #()))
  {{ RET #(decide (l = null)); True }}

end spec

end EtcdGrove
end Perennial
