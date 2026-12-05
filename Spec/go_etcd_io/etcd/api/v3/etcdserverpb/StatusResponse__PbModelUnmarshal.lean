/-
`(*etcdserverpb.StatusResponse).PbModelUnmarshal(b)` (#37 S4.3 batch I, 2026-12-04, pb37-h-s43r, `MemberAddResponse`'s spec with its second sub-message a `DowngradeInfo` and its repeated `Member` replaced by value fields, `PbStatusResponse.lean`; `proto.Unmarshal`): on an owned message in any
state, the reset and the decode at depth 10000; the decoded content (`statusRespDecodeC`), owned with its
sub-messages frozen (`statusRespOwnC`), or a parse error, the message owned in some state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse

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
abbrev StatusResponse.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ statusRespAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.StatusResponse.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match statusRespDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          statusRespAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ statusRespOwnC l c }}

end spec

end EtcdGrove
end Perennial
