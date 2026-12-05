/-
`(*membershippb.Attributes).PbModelMergeFrom(src)` (#37 IRR step 1, 2026-12-04, `etcdserverpb.Member`'s files without `ID`, `ClientURLs` and `IsLearner`; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `Attributes` being decoded (`attrsDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`attrsMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbAttributes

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
abbrev Attributes.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AttrsC) (src : Loc) (cs : AttrsC),
  {{ attrsDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ attrsRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType membershippb.Attributes.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); attrsDecSt l (if src = null then c else attrsMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
