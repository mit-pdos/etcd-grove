/-
`(*raxos.replica.src.ProposerMessage_Proposal).PbModelDecodeField(b, num, typ, depth)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx4, `DecideResponse`'s files with `RecorderResponse.Proposal`'s scalars and strings before the elements): `qpPmPropStep` (a
sub-message's bytes decoded into it, allocated empty if nil, by its `PbModelDecode` at `depth - 1`); at
`depth ≥ 3`, so that the element's decode (at `depth - 1`, which needs 2) is not refused for depth. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_Proposal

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
abbrev QpxProposerMessage_Proposal.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : QpPmPropC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 3 ≤ uint.nat depth →
  {{ qpPmPropDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_Proposal.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match qpPmPropStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', qpPmPropDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ qpPmPropDecSt l c' }}

end spec

end EtcdGrove
end Perennial
