/-
`(*etcdserverpb.AuthStatusResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, from `LeaseKeepAliveResponse`'s (batch B), by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthStatusResponse` being decoded (`authStatusRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusResponse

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
abbrev AuthStatusResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthStatusRespC) (src : Loc) (cs : AuthStatusRespC),
  {{ authStatusRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authStatusRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthStatusResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authStatusRespDecSt l (if src = null then c else authStatusRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
