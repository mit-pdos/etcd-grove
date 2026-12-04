/-
`(*wrapperspb.StringValue).PbModelUnmarshal(b)` (#37 S4.3, 2026-12-04, pb37-h-s43p: QuePaxa's `DecideResponse.ClientBatch.SingleMessage` files renamed, themselves `etcdserverpb.AuthRoleAddRequest`'s, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`strValAny`), resets it (`*m = StringValue{}`) and decodes `b` into it: the decoded content
(`strValDecodeC bs`), owned (`strValOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.types.known.wrapperspb.PbStringValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI google_golang_org.protobuf.types.known EtcdPb WrappersPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev StringValue.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ strValAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType wrapperspb.StringValue.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match strValDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          strValAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ strValOwnC l c }}

end spec

end EtcdGrove
end Perennial
