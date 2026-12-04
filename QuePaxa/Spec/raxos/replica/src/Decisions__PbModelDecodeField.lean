/-
`(*raxos.replica.src.Decisions).PbModelDecodeField(b, num, typ, depth)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe): `qpDecsStep` (a
sub-message's bytes decoded into it, allocated empty if nil, by its `PbModelDecode` at `depth - 1`); at
`depth ≥ 2`, so that the sub-message's decode is not refused for depth. Lean-first.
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
abbrev QpxDecisions.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : QpDecsC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → 2 ≤ uint.nat depth →
  {{ qpDecsDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match qpDecsStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', qpDecsDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ qpDecsDecSt l c' }}

end spec

end EtcdGrove
end Perennial
