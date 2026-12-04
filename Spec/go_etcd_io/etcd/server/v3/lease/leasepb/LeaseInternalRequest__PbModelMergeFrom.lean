/-
`(*leasepb.LeaseInternalRequest).PbModelMergeFrom(src)` (#37 S4.3 batch F, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseInternalRequest` being decoded (`leaseIntReqMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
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
abbrev LeaseInternalRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseIntReqC) (src : Loc) (cs : LeaseIntReqC),
  {{ leaseIntReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseIntReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseIntReqDecSt l (if src = null then c else leaseIntReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
