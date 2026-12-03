/-
`(*raftpb.Message).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `Message` being decoded holding `c` (`msgDecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes), and its snapshot's
conf state's lists and the input together shorter than `2^63` (`msgLen c + bs.length`:
`Snapshot.PbModelDecode`'s bound): `msgDecStep`, one record of `Wire.lean`'s decoder, its sub-messages at
depth `depth - 1`: a known field written into the message (`Type` (an enum: the varint's low 32 bits),
`To`, `From`, `Term`, `LogTerm`, `Index`, `Commit`, `RejectHint`, `Vote` (varints), `Reject` (the varint's
`≠ 0`), `Context` (length-delimited, copied); `Entries`: a fresh `Entry` decoded by
`Entry.PbModelDecode` at `depth - 1` and appended; `Snapshot`: decoded into the snapshot it holds, a
fresh empty one if nil, by `Snapshot.PbModelDecode` at `depth - 1`; `Responses`: a fresh `Message`
decoded by `Message.PbModelDecode` at `depth - 1` and appended), any other value skipped and kept in
the unknown fields, its tag re-encoded; the message after it and the length of the value. On an
error, the message is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgDec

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
abbrev raftpb.Message.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : MsgT) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → msgLen c + bs.length < 2 ^ 63 →
  {{ msgDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match msgDecStep (uint.nat (depth - W64 1)) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', msgDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ msgDecSt l c' }}

end spec

end EtcdGrove
end Perennial
