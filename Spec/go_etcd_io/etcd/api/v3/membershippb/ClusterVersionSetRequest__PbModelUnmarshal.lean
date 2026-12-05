/-
`(*membershippb.ClusterVersionSetRequest).PbModelUnmarshal(b)` (#37 IRR step 1, 2026-12-04, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in
any state (`clusterVersionSetReqAny`), resets it (`*m = ClusterVersionSetRequest{}`) and decodes `b` into it: the decoded content
(`clusterVersionSetReqDecodeC bs`), owned (`clusterVersionSetReqOwnC`), or a parse error, the message then owned in some state.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.membershippb.PbClusterVersionSetRequest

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
abbrev ClusterVersionSetRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ clusterVersionSetReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType membershippb.ClusterVersionSetRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match clusterVersionSetReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          clusterVersionSetReqAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ clusterVersionSetReqOwnC l c }}

end spec

end EtcdGrove
end Perennial
