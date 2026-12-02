/-
`(*walpb.Record).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one
field's value, `pbmodel_gen.go`; #37 stage S3c) on a record being decoded holding `c`
(`recDecSt`), for a tag's field number below `2^29` and wire type below 8 (what `PbModelDecode`
passes): `WalEnc.recStep`, one record of `Wire.lean`'s decoder: a known field (`Type`, `Crc` as
varints, `Data` length-delimited, copied) written into the record, any other value skipped and kept
in the unknown fields, its tag re-encoded; the record after it and the length of the value. On an
error, the record is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbRecordDec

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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : RecC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ recDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Record.ty @!! go!"PbModelDecodeField")) (Val #b))
      (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match recStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', recDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ recDecSt l c' }}

end spec

end EtcdGrove
end Perennial
