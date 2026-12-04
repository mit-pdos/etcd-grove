/-
`(*etcdserverpb.AuthRoleListResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04; by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthRoleListResponse` being decoded (`authRoleListRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`; `src`'s roles appended). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleListResponse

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
abbrev AuthRoleListResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleListRespC) (src : Loc) (cs : AuthRoleListRespC),
  {{ authRoleListRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authRoleListRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleListResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authRoleListRespDecSt l (if src = null then c else authRoleListRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
