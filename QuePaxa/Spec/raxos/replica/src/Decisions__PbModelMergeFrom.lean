/-
`(*raxos.replica.src.Decisions).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`Decisions` being decoded (`qpDecsMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions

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
abbrev QpxDecisions.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpDecsC) (src : Loc) (cs : QpDecsC),
  {{ qpDecsDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpDecsRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpDecsDecSt l (if src = null then c else qpDecsMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
