/-
`proto.Unmarshal(b, &leasepb.LeaseInternalResponse{})` (2026-12-22, for `leasehttp.TimeToLiveHTTP`), its message in the
decoding state (`EtcdPb.leaseIntRespDecSt`: every level owned), as `proto.UnmarshalIRR.spec` for `InternalRaftRequest`:
`leaseTimeToLive` hands the decoded `LeaseTimeToLiveResponse` to the gRPC handler, which writes its header.
`proto.UnmarshalPb.spec` gives the same content with the sub-message read-only. Of the protobuf model
(`models/protobuf-go/proto/model.go`; proved). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalResponse__PbModelUnmarshal
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `proto.Unmarshal(b, l)` into a `*leasepb.LeaseInternalResponse` (any value: `Unmarshal` resets it): on bytes the
decoder takes it returns `nil`, and the message holds their content, every level owned; on others a non-`nil` error. It
never panics and never retains `b`. -/
abbrev proto.UnmarshalLeaseIntResp.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc) (x : leasepb.LeaseInternalResponse),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗ l ↦ x }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType leasepb.LeaseInternalResponse.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match EtcdPb.leaseIntRespDecodeC bs with
      | some c => ⌜err = GoInterface.nil⌝ ∗ EtcdPb.leaseIntRespDecSt l c ∗ ⌜EtcdPb.leaseIntRespUfValid c⌝
      | none => ⌜err ≠ GoInterface.nil⌝ ∗ ∃ x' : leasepb.LeaseInternalResponse, l ↦ x' }}

end spec

end EtcdGrove
end Perennial
