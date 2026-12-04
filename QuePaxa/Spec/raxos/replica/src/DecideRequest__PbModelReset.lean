/-
`(*raxos.replica.src.DecideRequest).PbModelReset()` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe; `proto.Reset`): `*m = DecideRequest{}`, on an owned
message in any state. Lean-first.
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
abbrev QpxDecideRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ qpDecReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val raxos.replica.src.DecideRequest) }}

end spec

end EtcdGrove
end Perennial
