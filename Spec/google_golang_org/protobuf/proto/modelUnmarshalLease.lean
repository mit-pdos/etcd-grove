/-
`o.modelUnmarshal(b, m)` (the protobuf model's `UnmarshalOptions.Unmarshal`,
`models/protobuf-go/proto/model.go`) with the default options (`RecursionLimit` 0 or 10000, nothing
else set: what `proto.Unmarshal` passes) into a `*leasepb.Lease` at `l` holding anything: `modelOf`
dispatches to `PbModelUnmarshal`, whose post it is: the lease decoded from `b` (`hsDecodeC`, the lease's
schema being the hard state's), owned (`leaseDecSt`), and `nil`; or, when `b` does not decode, a non-nil
error. As `proto.modelUnmarshalRecord` (ax-codec, 2026-12-03). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDec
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
variable [go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

/-- See the file header. -/
abbrev proto.modelUnmarshalLease.spec : Prop :=
  ∀ (o : google_golang_org.protobuf.proto.UnmarshalOptions) (l : Loc)
    (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease) (b : GoSlice) (dq : DFrac) (bs : List w8),
  o.Merge' = false → o.AllowPartial' = false → o.DiscardUnknown' = false →
  o.Resolver' = GoInterface.nil → o.NoLazyDecoding' = false →
  (o.RecursionLimit' = W64 0 ∨ o.RecursionLimit' = W64 10000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ l ↦ v ∗ b ↦*{dq} bs }}
    (App (App (Val (o @!! google_golang_org.protobuf.proto.UnmarshalOptions.ty
      @!! go!"modelUnmarshal")) (Val #b))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match hsDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some c => ⌜err = GoInterface.nil⌝ ∗ leaseDecSt (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
