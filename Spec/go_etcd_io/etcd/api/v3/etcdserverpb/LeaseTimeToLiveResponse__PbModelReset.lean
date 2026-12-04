/-
`(*etcdserverpb.LeaseTimeToLiveResponse).PbModelReset()` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Reset`): `*m = LeaseTimeToLiveResponse{}`, on an owned
message in any state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseTimeToLiveResponse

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
abbrev LeaseTimeToLiveResponse.PbModelReset.spec : Prop :=
  ∀ (l : Loc),
  {{ leaseTTLRespAny (GF := GF) l }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseTimeToLiveResponse.ty @!! go!"PbModelReset")) (Val #()))
  {{ RET #(); l ↦ (zero_val etcdserverpb.LeaseTimeToLiveResponse) }}

end spec

end EtcdGrove
end Perennial
