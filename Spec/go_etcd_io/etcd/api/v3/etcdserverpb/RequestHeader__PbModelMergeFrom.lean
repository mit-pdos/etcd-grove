/-
`(*etcdserverpb.RequestHeader).PbModelMergeFrom(src)` (#37 IRR step 1, `DowngradeRequest`'s with its enum a `uint64` and a `uint64` field 3; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `RequestHeader` being decoded (`reqHeaderDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`reqHeaderMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRequestHeader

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
abbrev RequestHeader.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : ReqHeaderC) (src : Loc) (cs : ReqHeaderC),
  {{ reqHeaderDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ reqHeaderRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestHeader.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); reqHeaderDecSt l (if src = null then c else reqHeaderMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
