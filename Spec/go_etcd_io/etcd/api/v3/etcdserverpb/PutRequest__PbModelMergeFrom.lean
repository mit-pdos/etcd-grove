/-
`(*etcdserverpb.PutRequest).PbModelMergeFrom(src)` (#37 S4.1; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `PutRequest` being decoded (`putReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`putReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequestDec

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
abbrev PutRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : PutReqC) (src : Loc) (cs : PutReqC),
  {{ putReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ putReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); putReqDecSt l (if src = null then c else putReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
