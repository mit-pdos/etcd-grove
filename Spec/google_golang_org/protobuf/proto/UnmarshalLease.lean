/-
`proto.Unmarshal(b, m)` into a `*leasepb.Lease` (whatever it held) of a lease's record, over the protobuf
model's code (`models/protobuf-go/proto/decode.go`: `UnmarshalOptions{RecursionLimit: 10000}.
modelUnmarshal`, `modelOf`, the generated `PbModelUnmarshal`: reset, decode, required-field check): the
bytes `lease.leaseEnc id ttl rem` decode (no error) to a lease holding `id`, `ttl`, `rem`; `b` is only
read. What `schema.MustUnsafeGetAllLeases` was trusted for until 2026-12-03 (ax-codec). Lean-first.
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
abbrev proto.UnmarshalLease.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (id ttl rem : w64) (l : Loc)
    (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗
      b ↦*{dq} lease.leaseEnc id ttl rem ∗ l ↦ v }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l)))
  {{ RET #(GoInterface.nil); b ↦*{dq} lease.leaseEnc id ttl rem ∗
      ∃ v' : go_etcd_io.etcd.server.v3.lease.leasepb.Lease, l ↦ v' ∗
        ⌜v'.ID' = id ∧ v'.TTL' = ttl ∧ v'.RemainingTTL' = rem⌝ }}

end spec

end EtcdGrove
end Perennial
