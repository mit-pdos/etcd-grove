/-
`(*raftpb.ConfChangeV2).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `ConfChangeV2` being decoded holding `c` (`cc2DecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes): `cc2DecStep`, one
record of `Wire.lean`'s decoder: a known field (`Transition` (an enum: the varint's low 32 bits), `Changes` (a varint), `Context` (length-delimited, copied)) written into the message, any other value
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
abbrev raftpb.ConfChangeV2.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : CC2C) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ cc2DecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match cc2DecStep (uint.nat (depth - W64 1)) c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', cc2DecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ cc2DecSt l c' }}

end spec

end EtcdGrove
end Perennial
