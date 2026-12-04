/-
`(*etcdserverpb.AuthRoleGetResponse).PbModelMergeFrom(src)` (#37 S4.3, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthRoleGetResponse` being decoded (`authRoleGetRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetResponse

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
abbrev AuthRoleGetResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGetRespC) (src : Loc) (cs : AuthRoleGetRespC),
  {{ authRoleGetRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authRoleGetRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGetResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authRoleGetRespDecSt l (if src = null then c else authRoleGetRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
