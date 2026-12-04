/-
`(*leasepb.LeaseInternalResponse).PbModelMergeFrom(src)` (#37 S4.3 batch F, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseInternalResponse` being decoded (`leaseIntRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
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
abbrev LeaseInternalResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseIntRespC) (src : Loc) (cs : LeaseIntRespC),
  {{ leaseIntRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseIntRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseIntRespDecSt l (if src = null then c else leaseIntRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
