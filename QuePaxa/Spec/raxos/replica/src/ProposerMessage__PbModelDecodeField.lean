/-
`(*raxos.replica.src.ProposerMessage).PbModelDecodeField(b, num, typ, depth)` (#37 S4 QuePaxa, pb37-h-qpx5): `qpPmStep` (the
`Proposal`'s bytes decoded into it, allocated empty if nil, a `DecidedSlot`'s into a new element, appended, each by
its `PbModelDecode` at `depth - 1`); at `depth ≥ 4`, so that the `Proposal`'s decode (`depth ≥ 3`) is not refused
for depth. Lean-first.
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
abbrev QpxProposerMessage.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : QpPmC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 4 ≤ uint.nat depth →
  {{ qpPmDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match qpPmStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', qpPmDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ qpPmDecSt l c' }}

end spec

end EtcdGrove
end Perennial
