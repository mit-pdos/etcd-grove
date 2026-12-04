/-
`(*raxos.replica.src.DecideResponse).PbModelDecode(b, depth)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions`' files renamed with `ClientBatch` elements, by the S4.1 recipe): `qpDecRespDecodeInto`, merging, at
`depth ≥ 3` (an element is decoded at `depth - 1`, which its own `SingleMessage`s need at least 2). Lean-first.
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
abbrev QpxDecideResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : QpDecRespC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  3 ≤ uint.nat depth →
  {{ qpDecRespDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', qpDecRespDecSt l c' ∗
      ⌜match qpDecRespDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
