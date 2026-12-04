/-
`(*raxos.replica.src.Decisions_DecidedSlot).PbModelUnmarshal(b)` (#37 S4 QuePaxa, 2026-12-04, DecideRequest's files renamed, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`qpDecSlotAny`), resets it (`*m = Decisions_DecidedSlot{}`) and decodes `b` into it: the decoded content
(`qpDecSlotDecodeC bs`), owned (`qpDecSlotOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecisions_DecidedSlot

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
abbrev QpxDecisions_DecidedSlot.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ qpDecSlotAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.Decisions_DecidedSlot.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match qpDecSlotDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          qpDecSlotAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ qpDecSlotOwnC l c }}

end spec

end EtcdGrove
end Perennial
