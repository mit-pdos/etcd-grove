/-
`(*raxos.replica.src.RecorderResponse_Proposal).PbModelDecode(b, depth)` (#37 S4 QuePaxa, 2026-12-04, pb37-h-qpx2, `Decisions_DecidedSlot`'s files with three `int64`s before the strings, by the S4.1 recipe): `b` decoded into a `RecorderResponse_Proposal` being
decoded (`qpRrPropDecSt`), merging (`qpRrPropDecodeInto`); `false` at depth 0 or where it errs. Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbRecorderResponse_Proposal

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
abbrev QpxRecorderResponse_Proposal.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : QpRrPropC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ qpRrPropDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType raxos.replica.src.RecorderResponse_Proposal.ty @!! go!"PbModelDecode"))
      (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', qpRrPropDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match qpRrPropDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
