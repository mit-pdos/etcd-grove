/-
`(*leasepb.Lease).PbModelDecode(b, depth)` (the protobuf model's decoder, pbgen's `pbmodel_gen.go`,
protobuf-go's `unmarshalPointer`; ax-codec, 2026-12-03) on a lease being decoded holding `c`
(`leaseDecSt`): with `depth` 0 it fails; otherwise it succeeds iff `Wire.lean`'s decoder reads `bs`
(`hsDecodeInto c bs`, merging into `c`), leaving the lease holding exactly what that returns. On an
error the lease is left in some state. `b` is only read. As `raftpb.HardState`'s. Lean-first.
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
abbrev leasepb.Lease.PbModelDecode.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC) (b : GoSlice) (dq : DFrac) (bs : List w8) (depth : w64),
  {{ leaseDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty
      @!! go!"PbModelDecode")) (Val #b)) (Val #depth))
  {{ (ok : Bool), RET #ok; b ↦*{dq} bs ∗ ∃ c', leaseDecSt l c' ∗
      ⌜if depth = W64 0 then ok = false
        else match hsDecodeInto c bs with
          | none => ok = false
          | some c'' => ok = true ∧ c' = c''⌝ }}

end spec

end EtcdGrove
end Perennial
