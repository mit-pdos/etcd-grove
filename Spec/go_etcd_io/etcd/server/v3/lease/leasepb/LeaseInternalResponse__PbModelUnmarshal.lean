/-
`(*leasepb.LeaseInternalResponse).PbModelUnmarshal(b)` (#37 S4.3 batch F, by the S4.1 recipe; `proto.Unmarshal`): on an owned message in any
state, the reset and the decode at depth 10000; the decoded content (`leaseIntRespDecodeC`), owned with its
sub-messages frozen (`leaseIntRespOwnC`), or a parse error, the message owned in some state. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file ttlResp. -/
abbrev LeaseInternalResponse.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ leaseIntRespAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match leaseIntRespDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          leaseIntRespAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ leaseIntRespOwnC l c }}

/-- **`proto.Unmarshal`, its decoded content before the final freeze** (as `InternalRaftRequest.PbModelUnmarshal.specDec`;
2026-12-22, for `leaseTimeToLive`, which returns the decoded sub-message to a handler that writes its header): `spec`,
with the message in its decoding state (`leaseIntRespDecSt`: every level, the keys too, owned). -/
abbrev LeaseInternalResponse.PbModelUnmarshal.specDec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ leaseIntRespAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalResponse.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match leaseIntRespDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          leaseIntRespAny l
      | some c => ⌜err = GoInterface.nil⌝ ∗ leaseIntRespDecSt l c ∗ ⌜leaseIntRespUfValid c⌝ }}

end spec

end EtcdGrove
end Perennial
