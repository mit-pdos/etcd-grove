/-
`(*etcdserverpb.CompactionRequest).PbModelMergeFrom(src)` (#37 S4.3, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `CompactionRequest` being decoded (`compactReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`compactReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionRequest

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
abbrev CompactionRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : CompactReqC) (src : Loc) (cs : CompactReqC),
  {{ compactReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ compactReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.CompactionRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); compactReqDecSt l (if src = null then c else compactReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
