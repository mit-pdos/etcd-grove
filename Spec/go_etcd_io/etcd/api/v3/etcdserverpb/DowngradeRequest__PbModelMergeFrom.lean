/-
`(*etcdserverpb.DowngradeRequest).PbModelMergeFrom(src)` (#37 S4.3 batch I, `AuthenticateRequest`'s with an enum; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DowngradeRequest` being decoded (`downgradeReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`downgradeReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeRequest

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
abbrev DowngradeRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : DowngradeReqC) (src : Loc) (cs : DowngradeReqC),
  {{ downgradeReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ downgradeReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); downgradeReqDecSt l (if src = null then c else downgradeReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
