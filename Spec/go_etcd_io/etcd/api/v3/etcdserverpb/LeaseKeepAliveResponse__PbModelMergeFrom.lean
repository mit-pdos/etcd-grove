/-
`(*etcdserverpb.LeaseKeepAliveResponse).PbModelMergeFrom(src)` (#37 S4.3 batch B, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseKeepAliveResponse` being decoded (`leaseKeepAliveRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveResponse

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
abbrev LeaseKeepAliveResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseKeepAliveRespC) (src : Loc) (cs : LeaseKeepAliveRespC),
  {{ leaseKeepAliveRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseKeepAliveRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseKeepAliveResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseKeepAliveRespDecSt l (if src = null then c else leaseKeepAliveRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
