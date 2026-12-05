/-
`(*etcdserverpb.DowngradeInfo).PbModelMergeFrom(src)` (#37 S4.3 batch I, `DowngradeRequest`'s with a `bool` for its enum; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DowngradeInfo` being decoded (`downgradeInfoDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`downgradeInfoMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeInfo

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
abbrev DowngradeInfo.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeInfoC) (src : Loc) (cs : DowngradeInfoC),
  {{ downgradeInfoDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ downgradeInfoRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeInfo.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); downgradeInfoDecSt l (if src = null then c else downgradeInfoMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
