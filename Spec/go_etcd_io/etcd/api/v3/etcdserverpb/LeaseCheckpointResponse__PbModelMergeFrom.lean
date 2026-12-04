/-
`(*etcdserverpb.LeaseCheckpointResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseCheckpointResponse` being decoded (`leaseCheckpointRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointResponse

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
abbrev LeaseCheckpointResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseCheckpointRespC) (src : Loc) (cs : LeaseCheckpointRespC),
  {{ leaseCheckpointRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseCheckpointRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpointResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseCheckpointRespDecSt l (if src = null then c else leaseCheckpointRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
