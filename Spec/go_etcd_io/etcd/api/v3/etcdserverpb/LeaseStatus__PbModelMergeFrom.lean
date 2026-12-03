/-
`(*etcdserverpb.LeaseStatus).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `LeaseStatus` being decoded (`leaseStatusDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`leaseStatusMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseStatus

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
abbrev LeaseStatus.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseStatusC) (src : Loc) (cs : LeaseStatusC),
  {{ leaseStatusDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseStatusRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseStatus.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseStatusDecSt l (if src = null then c else leaseStatusMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
