/-
`(*leasepb.Lease).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, pbgen's `pbmodel_gen.go`; ax-codec, 2026-12-03) on a lease being decoded holding `c`
(`leaseDecSt`), for a tag's field number below `2^29` and wire type below 8 (what `PbModelDecode`
passes): `hsDecStep`, one record of `Wire.lean`'s decoder: a known field (`ID`, `TTL`,
`RemainingTTL` as varints) written into the lease, any other value skipped and kept in the unknown
fields, its tag re-encoded; the lease after it and the length of the value. On an error, the lease
is left in some state. `b` is only read. As `raftpb.HardState`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDec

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
abbrev leasepb.Lease.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ leaseDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty
      @!! go!"PbModelDecodeField")) (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match hsDecStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', leaseDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ leaseDecSt l c' }}

end spec

end EtcdGrove
end Perennial
