/-
`(*raftpb.Entry).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on an entry being decoded holding `c` (`entDecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes): `entDecStep`, one
record of `Wire.lean`'s decoder: a known field (`Type`, its varint's low 32 bits; `Term`, `Index` as
varints; `Data` length-delimited, copied) written into the entry, any other value skipped and kept in
the unknown fields, its tag re-encoded; the entry after it and the length of the value. On an error,
the entry is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryDec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev raftpb.Entry.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : EntryC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ entDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.Entry.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match entDecStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', entDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ entDecSt l c' }}

end spec

end EtcdGrove
end Perennial
