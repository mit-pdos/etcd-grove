/-
`(*raxos.replica.src.DecideRequest).PbModelMergeFrom(src)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `DecideRequest` being decoded (`qpDecReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`qpDecReqMergeC`). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideRequest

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
abbrev QpxDecideRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : QpDecReqC) (src : Loc) (cs : QpDecReqC),
  {{ qpDecReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ qpDecReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); qpDecReqDecSt l (if src = null then c else qpDecReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
