/-
`(*leasepb.LeaseInternalResponse).PbModelReset()` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Reset`): `*m = LeaseInternalResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file ttlResp. -/
abbrev LeaseInternalResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ leaseIntRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val leasepb.LeaseInternalResponse) }}

end spec

end EtcdGrove
end Perennial
