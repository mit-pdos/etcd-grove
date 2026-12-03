/-
`(*leasepb.Lease).PbModelAppend(b, cached)` (the protobuf model's append method, pbgen's
`pbmodel_gen.go`) on a lease without unknown fields (read at any fraction): appends its encoding
(`lease.leaseEnc`: the non-zero fields in number order) to `b` and returns it and `nil`, whatever
`cached` (a `Lease` has no message field). The result may share `b`'s array (Go's `append`:
`sliceKeep`). As `raftpb.HardState`'s, for an owned message. (ax-codec, 2026-12-03.)
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRecord
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
abbrev leasepb.Lease.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (q : DFrac) (v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease) (b : GoSlice) (bs : List w8) (cached : Bool),
  v.unknownFields' = slice.nil →
  {{ (l ↦{q} v : IProp GF) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.leasepb.Lease.ty @!! go!"PbModelAppend")) (Val #b))
      (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil)); l ↦{q} v ∗
      b' ↦* (bs ++ lease.leaseEnc v.ID' v.TTL' v.RemainingTTL') ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
      sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
