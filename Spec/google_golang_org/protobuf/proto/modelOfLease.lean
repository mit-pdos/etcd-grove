/-
`proto.modelOf(m)` (the protobuf model's dispatch, `models/protobuf-go/proto/model.go`) at a
`*leasepb.Lease`: the type assertion to the methods' interface (`pbModelMessage`) succeeds (the
generated `PbModel*` methods are in `*Lease`'s method set, `leasepb.Assumptions`), so it returns `m`
itself, as that interface's value. As `proto.modelOfRecord` (ax-codec, 2026-12-03).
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
abbrev proto.modelOfLease.spec : Prop :=
  ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto }}
    (App (Val (@! google_golang_org.protobuf.proto.modelOf)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l)))
  {{ RET #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l); True }}

end spec

end EtcdGrove
end Perennial
