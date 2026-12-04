/-
`(*leasepb.LeaseInternalRequest).PbModelReset()` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Reset`): `*m = LeaseInternalRequest{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequest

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

/-- See the file ttlReq. -/
abbrev LeaseInternalRequest.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ leaseIntReqAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalRequest.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val leasepb.LeaseInternalRequest) }}

end spec

end EtcdGrove
end Perennial
