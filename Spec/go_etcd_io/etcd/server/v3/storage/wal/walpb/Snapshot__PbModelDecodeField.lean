/-
`(*walpb.Snapshot).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `walpb.Snapshot` being decoded holding `c` (`wsnapDecSt`,
the content in the WAL's vocabulary, `WalEnc.WalSnapC`), for a tag's field number below `2^29` and wire
type below 8 (what `PbModelDecode` passes), and the conf state's lists and the input together shorter
than `2^63` (`wsnapLen c + bs.length`: `ConfState.PbModelDecode`'s bound): `wsnapDecStep`, one record of
`Wire.lean`'s decoder, its conf state at depth `depth - 1`: a known field (`Index`, `Term` (varints),
`ConfState` (length-delimited: decoded into the conf state it holds, a fresh empty one if nil, by
raft's `ConfState.PbModelDecode` at `depth - 1`, `csDecodeInto`)) written into the message, any other
value skipped and kept in the unknown fields, its tag re-encoded; the message after it and the length
of the value. On an error, the message is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotDec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → wsnapLen c + bs.length < 2 ^ 63 →
  {{ wsnapDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"PbModelDecodeField")) (Val #b))
      (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match wsnapDecStep (uint.nat (depth - W64 1)) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', wsnapDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ wsnapDecSt l c' }}

end spec

end EtcdGrove
end Perennial
