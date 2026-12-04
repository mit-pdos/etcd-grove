/-
`(*etcdserverpb.LeaseKeepAliveRequest).PbModelMergeFrom(src)` (#37 S4.3 batch B, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `LeaseKeepAliveRequest` being decoded (`leaseKeepAliveReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`leaseKeepAliveReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseKeepAliveRequest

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
abbrev LeaseKeepAliveRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : LeaseKeepAliveReqC) (src : Loc) (cs : LeaseKeepAliveReqC),
  {{ leaseKeepAliveReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ leaseKeepAliveReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseKeepAliveRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); leaseKeepAliveReqDecSt l (if src = null then c else leaseKeepAliveReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
