/-
`(*raxos.replica.src.RecorderResponse).PbModelDecode(b, depth)` (#37 S4 QuePaxa, pb37-h-qpx3): `qpRrDecodeInto`, merging, at
`depth ≥ 2`. Lean-first.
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
abbrev QpxRecorderResponse.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : QpRrC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ qpRrDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', qpRrDecSt l c' ∗
      ⌜match qpRrDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
