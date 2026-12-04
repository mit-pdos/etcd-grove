/-
`(*raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage).PbModelUnmarshal(b)` (#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`qpPmSingleAny`), resets it (`*m = ProposerMessage_ClientBatch_SingleMessage{}`) and decodes `b` into it: the decoded content
(`qpPmSingleDecodeC bs`), owned (`qpPmSingleOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbProposerMessage_ClientBatch_SingleMessage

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
abbrev QpxProposerMessage_ClientBatch_SingleMessage.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ qpPmSingleAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match qpPmSingleDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          qpPmSingleAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ qpPmSingleOwnC l c }}

end spec

end EtcdGrove
end Perennial
