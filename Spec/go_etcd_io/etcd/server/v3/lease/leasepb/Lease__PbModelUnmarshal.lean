/-
`(*leasepb.Lease).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
pbgen's `pbmodel_gen.go`; ax-codec, 2026-12-03): the lease reset, then `bs` decoded into it. It
succeeds (a nil error) iff `Wire.lean`'s decoder reads `bs` at the lease's schema (`hsDecodeC bs = some
c`, the hard state's decoder: the same schema), leaving the lease holding exactly `c` (`leaseDecSt`);
otherwise it returns a non-nil error and nothing is claimed of the lease. `b` is only read. As
`raftpb.HardState`'s. Lean-first.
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
abbrev leasepb.Lease.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease) (b : GoSlice) (dq : DFrac)
    (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty
      @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match hsDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some c => ⌜err = GoInterface.nil⌝ ∗ leaseDecSt (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
