/-
`(*leasepb.Lease).PbModelSize(cached)` (the protobuf model's size method, pbgen's `pbmodel_gen.go`;
#37's same-package methods) on an owned lease without unknown fields: with `cached` false, the length
of its encoding (`lease.leaseEnc` of its three fields), stored (plus one) into its size cache; with
`cached`, nothing said of the result. Either way only the size cache may change. (ax-codec,
2026-12-03: what `proto.Marshal` of a lease, `schema.MustUnsafePutLease`, runs.)
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRecord
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb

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
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasepb.Assumptions]

/-- See the file header. -/
abbrev leasepb.Lease.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease) (cached : Bool), v.unknownFields' = slice.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ l ↦ v }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; (∃ sc : w32, l ↦ ({ v with sizeCache' := sc } : go_etcd_io.etcd.server.v3.lease.leasepb.Lease)) ∗
      ⌜cached = false → sint.Z n = (lease.leaseEnc v.ID' v.TTL' v.RemainingTTL').length⌝ }}

end spec

end EtcdGrove
end Perennial
