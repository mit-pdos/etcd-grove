/-
`(*etcdserverpb.AuthUserGrantRoleResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthUserGrantRoleResponse` being decoded (`authUserGrantRoleRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserGrantRoleResponse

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
abbrev AuthUserGrantRoleResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserGrantRoleRespC) (src : Loc) (cs : AuthUserGrantRoleRespC),
  {{ authUserGrantRoleRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserGrantRoleRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserGrantRoleResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserGrantRoleRespDecSt l (if src = null then c else authUserGrantRoleRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
