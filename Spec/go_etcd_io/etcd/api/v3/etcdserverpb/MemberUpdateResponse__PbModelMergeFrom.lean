/-
`(*etcdserverpb.MemberUpdateResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, `MemberRemoveResponse`'s files renamed, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`MemberUpdateResponse` being decoded (`memberUpdRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateResponse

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
abbrev MemberUpdateResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberUpdRespC) (src : Loc) (cs : MemberUpdRespC),
  {{ memberUpdRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberUpdRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberUpdRespDecSt l (if src = null then c else memberUpdRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
