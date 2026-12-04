/-
`(*raxos.replica.src.RecorderResponse).PbModelMergeFrom(src)` (#37 S4 QuePaxa, pb37-h-qpx3): a frozen `src` (or nil) merged into a
`RecorderResponse` being decoded (`qpRrMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxRecorderResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpRrC) (src : Loc) (cs : QpRrC),
  {{ qpRrDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpRrRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpRrDecSt l (if src = null then c else qpRrMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
