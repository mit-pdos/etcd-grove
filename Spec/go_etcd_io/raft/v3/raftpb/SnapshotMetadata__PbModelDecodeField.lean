/-
`(*raftpb.SnapshotMetadata).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `SnapshotMetadata` being decoded holding `c` (`smDecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes), and
the nested conf state's lists and the input together shorter than `2^63` (`smLen c + bs.length`: `ConfState.PbModelDecode`'s bound): `smDecStep`, one record of `Wire.lean`'s decoder, its conf state at depth `depth - 1`: a known field
(`ConfState` (length-delimited: decoded into the conf state it holds, a fresh empty one if nil, by `ConfState.PbModelDecode` at `depth - 1`, `csDecodeInto`), `Index`, `Term` (varints)) written into the message, any other value skipped and kept in the unknown fields,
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
abbrev raftpb.SnapshotMetadata.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : SnapMetaC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → smLen c + bs.length < 2 ^ 63 →
  {{ smDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match smDecStep (uint.nat (depth - W64 1)) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', smDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ smDecSt l c' }}

end spec

end EtcdGrove
end Perennial
