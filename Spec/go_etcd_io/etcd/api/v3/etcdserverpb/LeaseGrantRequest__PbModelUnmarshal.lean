/-
`(*etcdserverpb.LeaseGrantRequest).PbModelUnmarshal(b)` (#37 S4.3, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`leaseGrantReqAny`), resets it (`*m = LeaseGrantRequest{}`) and decodes `b` into it: the decoded content
(`leaseGrantReqDecodeC bs`), owned (`leaseGrantReqOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantRequest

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
abbrev LeaseGrantRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ leaseGrantReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.LeaseGrantRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match leaseGrantReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          leaseGrantReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ leaseGrantReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
