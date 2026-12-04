/-
`(*etcdserverpb.StatusResponse).PbModelMergeFrom(src)` (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r, `MemberAddResponse`'s spec with its second sub-message a `DowngradeInfo` and its repeated `Member` replaced by value fields, `PbStatusResponse.lean`): a frozen `src` (or nil) merged into a
`StatusResponse` being decoded (`statusRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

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
abbrev StatusResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : StatusRespC) (src : Loc) (cs : StatusRespC),
  {{ statusRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ statusRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); statusRespDecSt l (if src = null then c else statusRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
