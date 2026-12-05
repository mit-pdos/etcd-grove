/-
`(*etcdserverpb.LeaseCheckpointRequest).PbModelMergeFrom(src)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`LeaseCheckpointRequest` being decoded (`leaseCheckpointReqMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseCheckpointRequest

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
abbrev LeaseCheckpointRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseCheckpointReqC) (src : Loc) (cs : LeaseCheckpointReqC),
  {{ leaseCheckpointReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseCheckpointReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseCheckpointRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseCheckpointReqDecSt l (if src = null then c else leaseCheckpointReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
