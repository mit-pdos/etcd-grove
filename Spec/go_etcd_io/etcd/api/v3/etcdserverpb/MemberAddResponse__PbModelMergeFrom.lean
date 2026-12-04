/-
`(*etcdserverpb.MemberAddResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files with a singular `Member` (field 2) handled as its `Header` is (`optMember`, as `PutResponse`'s `optKv`), by the S4.1 recipe): a frozen `src` (or nil) merged into a
`MemberAddResponse` being decoded (`memberAddRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddResponse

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
abbrev MemberAddResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberAddRespC) (src : Loc) (cs : MemberAddRespC),
  {{ memberAddRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberAddRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberAddRespDecSt l (if src = null then c else memberAddRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
