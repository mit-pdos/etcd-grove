/-
`(*etcdserverpb.DowngradeVersionTestRequest).PbModelMergeFrom(src)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DowngradeVersionTestRequest` being decoded (`downgradeVersionTestReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`downgradeVersionTestReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequest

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
abbrev DowngradeVersionTestRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeVersionTestReqC) (src : Loc) (cs : DowngradeVersionTestReqC),
  {{ downgradeVersionTestReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ downgradeVersionTestReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); downgradeVersionTestReqDecSt l (if src = null then c else downgradeVersionTestReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
