/-
`(*mvccpb.Event).PbModelMergeFrom(src)` (#37 S4.3 batch G): a frozen `src` (or nil) merged into a
`Event` being decoded (`eventMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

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
abbrev mvccpb.Event.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : EventC) (src : Loc) (cs : EventC),
  {{ eventDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ eventRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); eventDecSt l (if src = null then c else eventMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
