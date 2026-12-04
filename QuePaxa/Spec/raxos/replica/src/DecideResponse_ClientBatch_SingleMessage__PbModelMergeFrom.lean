/-
`(*raxos.replica.src.DecideResponse_ClientBatch_SingleMessage).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DecideResponse_ClientBatch_SingleMessage` being decoded (`qpDrSingleDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`qpDrSingleMergeC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessage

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
abbrev QpxDecideResponse_ClientBatch_SingleMessage.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpDrSingleC) (src : Loc) (cs : QpDrSingleC),
  {{ qpDrSingleDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpDrSingleRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpDrSingleDecSt l (if src = null then c else qpDrSingleMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
