/-
`(*membershippb.ClusterVersionSetRequest).PbModelReset()` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Reset`): `*m = ClusterVersionSetRequest{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev ClusterVersionSetRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ clusterVersionSetReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterVersionSetRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val membershippb.ClusterVersionSetRequest) }}

end spec

end EtcdGrove
end Perennial
