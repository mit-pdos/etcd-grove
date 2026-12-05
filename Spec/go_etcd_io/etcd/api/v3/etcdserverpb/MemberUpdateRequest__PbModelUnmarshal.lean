/-
`(*etcdserverpb.MemberUpdateRequest).PbModelUnmarshal(b)` (#37 S4.3 batch H, 2026-12-04, QuePaxa's `Decisions_DecidedSlot`'s files renamed, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`memberUpdReqAny`), resets it (`*m = MemberUpdateRequest{}`) and decodes `b` into it: the decoded content
(`memberUpdReqDecodeC bs`), owned (`memberUpdReqOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequest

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
abbrev MemberUpdateRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ memberUpdReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match memberUpdReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          memberUpdReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ memberUpdReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
