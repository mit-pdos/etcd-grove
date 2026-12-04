/-
`(*etcdserverpb.AuthRoleGrantPermissionRequest).PbModelMergeFrom(src)` (#37 S4.3 batch H, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthRoleGrantPermissionRequest` being decoded (`authRoleGrantPermissionReqMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequest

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
abbrev AuthRoleGrantPermissionRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionReqC) (src : Loc) (cs : AuthRoleGrantPermissionReqC),
  {{ authRoleGrantPermissionReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authRoleGrantPermissionReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authRoleGrantPermissionReqDecSt l (if src = null then c else authRoleGrantPermissionReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
