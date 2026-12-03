/-
`proto.Marshal(m)` of an owned `*leasepb.Lease` without unknown fields, over the protobuf model's code
(`models/protobuf-go/proto/encode.go`: `modelOf`, `MarshalOptions{}.modelMarshal(nil, x)`, and the
non-nil empty slice for an empty encoding, `modelEmptyBytes`): a slice holding `lease.leaseEnc` of its
three fields, and `nil`; only the size cache changed. No axiom: what `schema.MustUnsafePutLease` was
trusted for until 2026-12-03 (ax-codec).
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
abbrev proto.MarshalLease.spec : Prop :=
  ∀ (l : Loc) (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease), v.unknownFields' = slice.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ l ↦ v }}
    (App (Val (@! google_golang_org.protobuf.proto.Marshal)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l)))
  {{ (d : GoSlice), RET (PairV #d #(GoInterface.nil));
      (∃ sc : w32, l ↦ ({ v with sizeCache' := sc } : go_etcd_io.etcd.server.v3.lease.leasepb.Lease)) ∗
      d ↦* lease.leaseEnc v.ID' v.TTL' v.RemainingTTL' }}

end spec

end EtcdGrove
end Perennial
