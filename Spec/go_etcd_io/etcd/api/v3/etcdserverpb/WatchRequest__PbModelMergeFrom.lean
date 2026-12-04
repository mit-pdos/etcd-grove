/-
`(*etcdserverpb.WatchRequest).PbModelMergeFrom(src)` (#37 S4.3 batch G): a frozen `src` (or nil) merged into a
`WatchRequest` being decoded or merged into (`watchReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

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
abbrev WatchRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : WatchReqC) (src : Loc) (cs : WatchReqC),
  {{ watchReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ watchReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); watchReqDecSt l (if src = null then c else watchReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
