/-
`(*membershippb.DowngradeInfoSetRequest).PbModelUnmarshal(b)` (#37 IRR step 1, 2026-12-04, `DowngradeRequest`'s with a `bool` for its enum; `proto.Unmarshal`): on an owned message in
any state (`downgradeInfoSetReqAny`), resets it (`*m = DowngradeInfoSetRequest{}`) and decodes `b` into it: the decoded content
(`downgradeInfoSetReqDecodeC bs`), owned (`downgradeInfoSetReqOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbDowngradeInfoSetRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev DowngradeInfoSetRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ downgradeInfoSetReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType membershippb.DowngradeInfoSetRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match downgradeInfoSetReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          downgradeInfoSetReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ downgradeInfoSetReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
