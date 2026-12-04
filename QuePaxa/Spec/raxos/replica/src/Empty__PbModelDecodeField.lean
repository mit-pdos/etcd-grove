/-
`(*raxos.replica.src.Empty).PbModelDecodeField(b, num, typ, depth)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesRequest's files renamed, by the S4.1 recipe): one record's value,
after its tag numbered `num` of wire type `typ`, into a `Empty` being decoded (`qpEmptyDecSt`): what
`qpEmptyStep` says (a known field written, any other record skipped and kept in the unknown fields), the
length of the value, or `false`. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbEmpty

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
abbrev QpxEmpty.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : QpEmptyC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ qpEmptyDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Empty.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match qpEmptyStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', qpEmptyDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ qpEmptyDecSt l c' }}

end spec

end EtcdGrove
end Perennial
