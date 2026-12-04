/-
`(*raxos.replica.src.DecideResponse_ClientBatch).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, Decisions' files renamed (from etcdserverpb.LeaseLeasesResponse's), by the S4.1 recipe): a frozen `src` (or nil) merged into a
`DecideResponse_ClientBatch` being decoded (`qpDrBatchMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch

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
abbrev QpxDecideResponse_ClientBatch.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpDrBatchC) (src : Loc) (cs : QpDrBatchC),
  {{ qpDrBatchDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpDrBatchRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpDrBatchDecSt l (if src = null then c else qpDrBatchMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
