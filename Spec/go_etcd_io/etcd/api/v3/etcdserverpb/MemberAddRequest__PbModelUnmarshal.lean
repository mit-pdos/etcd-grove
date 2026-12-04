/-
`(*etcdserverpb.MemberAddRequest).PbModelUnmarshal(b)` (#37 S4.3 batch H, 2026-12-04, `Member`'s files without `ID`, `Name` and `ClientURLs`, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`memberAddReqAny`), resets it (`*m = MemberAddRequest{}`) and decodes `b` into it: the decoded content
(`memberAddReqDecodeC bs`), owned (`memberAddReqOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequest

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
abbrev MemberAddRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ memberAddReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match memberAddReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          memberAddReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ memberAddReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
