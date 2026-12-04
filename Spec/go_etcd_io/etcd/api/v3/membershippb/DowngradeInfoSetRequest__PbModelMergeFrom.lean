/-
`(*membershippb.DowngradeInfoSetRequest).PbModelMergeFrom(src)` (#37 IRR step 1, 2026-12-04, `DowngradeRequest`'s with a `bool` for its enum; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DowngradeInfoSetRequest` being decoded (`downgradeInfoSetReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`downgradeInfoSetReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequest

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
abbrev DowngradeInfoSetRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeInfoSetReqC) (src : Loc) (cs : DowngradeInfoSetReqC),
  {{ downgradeInfoSetReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ downgradeInfoSetReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); downgradeInfoSetReqDecSt l (if src = null then c else downgradeInfoSetReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
