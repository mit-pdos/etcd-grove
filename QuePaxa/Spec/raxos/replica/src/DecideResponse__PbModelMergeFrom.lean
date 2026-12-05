/-
`(*raxos.replica.src.DecideResponse).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`DecideResponse` being decoded (`qpDecRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse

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
abbrev QpxDecideResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpDecRespC) (src : Loc) (cs : QpDecRespC),
  {{ qpDecRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpDecRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpDecRespDecSt l (if src = null then c else qpDecRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
