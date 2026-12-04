/-
`(*etcdserverpb.AuthRoleGrantPermissionResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthRoleGrantPermissionResponse` being decoded (`authRoleGrantPermissionRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionResponse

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
abbrev AuthRoleGrantPermissionResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGrantPermissionRespC) (src : Loc) (cs : AuthRoleGrantPermissionRespC),
  {{ authRoleGrantPermissionRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authRoleGrantPermissionRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authRoleGrantPermissionRespDecSt l (if src = null then c else authRoleGrantPermissionRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
