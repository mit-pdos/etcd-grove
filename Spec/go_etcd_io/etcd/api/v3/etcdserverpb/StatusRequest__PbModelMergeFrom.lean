/-
`(*etcdserverpb.StatusRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `StatusRequest` being decoded (`statusReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`statusReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusRequest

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
abbrev StatusRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : StatusReqC) (src : Loc) (cs : StatusReqC),
  {{ statusReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ statusReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); statusReqDecSt l (if src = null then c else statusReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
