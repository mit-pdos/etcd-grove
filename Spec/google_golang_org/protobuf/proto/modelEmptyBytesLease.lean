/-
`proto.modelEmptyBytes(x)` (the protobuf model, `models/protobuf-go/proto/model.go`: protobuf-go's
`emptyBytesForMessage`) at a non-nil `*leasepb.Lease`: the empty slice `emptyBuf[:]` (not nil), which
holds no byte. (ax-codec, 2026-12-03.)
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
abbrev proto.modelEmptyBytesLease.spec : Prop :=
  ∀ (l : Loc), l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
    (App (Val (@! google_golang_org.protobuf.proto.modelEmptyBytes)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l)))
  {{ (s : GoSlice), RET #s; s ↦* ([] : List w8) }}

end spec

end EtcdGrove
end Perennial
