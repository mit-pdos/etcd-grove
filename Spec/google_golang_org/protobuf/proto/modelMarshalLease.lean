/-
`o.modelMarshal(b, x)` (the protobuf model's `MarshalOptions.marshal`, `models/protobuf-go/proto/
model.go`) at an owned `*leasepb.Lease` without unknown fields, for options that neither use the cached
size nor allow partial messages: the size pass (`PbModelSize(false)`, the encoding's length), `b` grown if it does not fit
(`growcap`, a fresh slice with `b`'s bytes), the append pass (`PbModelAppend`) and the required-field
check (`PbModelIsInit`, `true`): `b`'s bytes then `lease.leaseEnc` of the lease, and `nil`; only the
lease's size cache changed. (ax-codec, 2026-12-03.)
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRecord
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

/-- See the file header. -/
abbrev proto.modelMarshalLease.spec : Prop :=
  ∀ (o : google_golang_org.protobuf.proto.MarshalOptions) (l : Loc) (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease) (b : GoSlice)
    (xs : List w8),
  o.UseCachedSize' = false → o.AllowPartial' = false → v.unknownFields' = slice.nil →
  xs.length < 2 ^ 40 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ l ↦ v ∗ b ↦* xs ∗
      ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (o @!! google_golang_org.protobuf.proto.MarshalOptions.ty @!! go!"modelMarshal"))
      (Val #b)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l)))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      (∃ sc : w32, l ↦ ({ v with sizeCache' := sc } : go_etcd_io.etcd.server.v3.lease.leasepb.Lease)) ∗
      b' ↦* (xs ++ lease.leaseEnc v.ID' v.TTL' v.RemainingTTL') ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
