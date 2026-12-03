/-
`(*etcdserverpb.LeaseRevokeResponse).PbModelMergeFrom(src)` (#37 S4.3, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseRevokeResponse` being decoded (`leaseRevokeRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse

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
abbrev LeaseRevokeResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseRevokeRespC) (src : Loc) (cs : LeaseRevokeRespC),
  {{ leaseRevokeRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseRevokeRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseRevokeRespDecSt l (if src = null then c else leaseRevokeRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
