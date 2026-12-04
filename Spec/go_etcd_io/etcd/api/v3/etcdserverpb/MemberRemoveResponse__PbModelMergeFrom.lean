/-
`(*etcdserverpb.MemberRemoveResponse).PbModelMergeFrom(src)` (#37 S4.3 batch H, 2026-12-04, `LeaseLeasesResponse`'s files with `Member` elements, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`MemberRemoveResponse` being decoded (`memberRemoveRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberRemoveResponse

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
abbrev MemberRemoveResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MemberRemoveRespC) (src : Loc) (cs : MemberRemoveRespC),
  {{ memberRemoveRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ memberRemoveRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberRemoveResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); memberRemoveRespDecSt l (if src = null then c else memberRemoveRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
