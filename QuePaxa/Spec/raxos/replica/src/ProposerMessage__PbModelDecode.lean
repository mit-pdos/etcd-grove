/-
`(*raxos.replica.src.ProposerMessage).PbModelDecode(b, depth)` (#37 S4 QuePaxa, pb37-h-qpx5): `qpPmDecodeInto`, merging, at
`depth ≥ 4` (the `Proposal` is decoded at `depth - 1`, which its own `PbModelDecode` needs at least 3). Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage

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
abbrev QpxProposerMessage.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : QpPmC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  4 ≤ uint.nat depth →
  {{ qpPmDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', qpPmDecSt l c' ∗
      ⌜match qpPmDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
