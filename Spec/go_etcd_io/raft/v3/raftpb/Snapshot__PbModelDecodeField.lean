/-
`(*raftpb.Snapshot).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `Snapshot` being decoded holding `c` (`snapDecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes), and
the nested conf state's lists and the input together shorter than `2^63` (`snapLen c + bs.length`: `ConfState.PbModelDecode`'s bound): `snapDecStep`, one record of `Wire.lean`'s decoder, its metadata at depth `depth - 1`: a known field
(`Data` (length-delimited, copied), `Metadata` (length-delimited: decoded into the metadata it holds, a fresh empty one if nil, by `SnapshotMetadata.PbModelDecode` at `depth - 1`, `smDecodeInto`)) written into the message, any other value skipped and kept in the unknown fields,
its tag re-encoded; the message after it and the length of the value. On an error, the message is
left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbSnapDec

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
abbrev raftpb.Snapshot.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : SnapC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → snapLen c + bs.length < 2 ^ 63 →
  {{ snapDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match snapDecStep (uint.nat (depth - W64 1)) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', snapDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ snapDecSt l c' }}

end spec

end EtcdGrove
end Perennial
