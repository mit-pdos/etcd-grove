/-
`(*raxos.replica.src.Decisions).PbModelDecode(b, depth)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.LeaseLeasesResponse's files renamed, by the S4.1 recipe): `qpDecsDecodeInto`, merging, at
`depth ≥ 2`. Lean-first.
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
abbrev QpxDecisions.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : QpDecsC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  2 ≤ uint.nat depth →
  {{ qpDecsDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', qpDecsDecSt l c' ∗
      ⌜match qpDecsDecodeInto c bs with
        | none => ok = false
        | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
