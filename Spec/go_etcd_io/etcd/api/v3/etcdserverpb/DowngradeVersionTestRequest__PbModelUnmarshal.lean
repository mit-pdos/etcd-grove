/-
`(*etcdserverpb.DowngradeVersionTestRequest).PbModelUnmarshal(b)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`downgradeVersionTestReqAny`), resets it (`*m = DowngradeVersionTestRequest{}`) and decodes `b` into it: the decoded content
(`downgradeVersionTestReqDecodeC bs`), owned (`downgradeVersionTestReqOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDowngradeVersionTestRequest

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
abbrev DowngradeVersionTestRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ downgradeVersionTestReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DowngradeVersionTestRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match downgradeVersionTestReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          downgradeVersionTestReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ downgradeVersionTestReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
