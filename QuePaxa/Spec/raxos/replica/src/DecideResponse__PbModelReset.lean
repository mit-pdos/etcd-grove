/-
`(*raxos.replica.src.DecideResponse).PbModelReset()` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe; `proto.Reset`): `*m = DecideResponse{}`, on an owned
message in any state. Lean-first.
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
abbrev QpxDecideResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ qpDecRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val raxos.replica.src.DecideResponse) }}

end spec

end EtcdGrove
end Perennial
