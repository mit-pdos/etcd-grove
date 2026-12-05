/-
`(*etcdserverpb.MemberListResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`MemberListResponse` being decoded (`memberListRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListResponse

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
abbrev MemberListResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberListRespC) (src : Loc) (cs : MemberListRespC),
  {{ memberListRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberListRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberListResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberListRespDecSt l (if src = null then c else memberListRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
