/-
`(*etcdserverpb.DefragmentRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DefragmentRequest` being decoded (`defragReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`defragReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDefragmentRequest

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
abbrev DefragmentRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : DefragReqC) (src : Loc) (cs : DefragReqC),
  {{ defragReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ defragReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DefragmentRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); defragReqDecSt l (if src = null then c else defragReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
