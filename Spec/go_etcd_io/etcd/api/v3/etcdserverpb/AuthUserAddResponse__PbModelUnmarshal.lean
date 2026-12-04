/-
`(*etcdserverpb.AuthUserAddResponse).PbModelUnmarshal(b)` (#37 S4.3 batch B, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in any
state, the reset and the decode at depth 10000; the decoded content (`authUserAddRespDecodeC`), owned with its
sub-messages frozen (`authUserAddRespOwnC`), or a parse error, the message owned in some state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse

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
abbrev AuthUserAddResponse.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ authUserAddRespAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddResponse.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match authUserAddRespDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          authUserAddRespAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ authUserAddRespOwnC l c }}

end spec

end EtcdGrove
end Perennial
