/-
`(*raftpb.ConfChange).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `ConfChange` being decoded holding `c` (`cc1DecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes): `cc1DecStep`, one
record of `Wire.lean`'s decoder: a known field (`Id` (a varint), `Type` (an enum: the varint's low 32 bits), `NodeId` (a varint), `Context` (length-delimited, copied)) written into the message, any other value
skipped and kept in the unknown fields, its tag re-encoded; the message after it and the length of
the value. On an error, the message is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeDec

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
abbrev raftpb.ConfChange.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : CC1C) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ cc1DecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfChange.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match cc1DecStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', cc1DecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ cc1DecSt l c' }}

end spec

end EtcdGrove
end Perennial
