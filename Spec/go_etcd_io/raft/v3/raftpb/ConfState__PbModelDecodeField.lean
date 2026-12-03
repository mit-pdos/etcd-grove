/-
`(*raftpb.ConfState).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one field's
value, `pbmodel_gen.go`; #37 stage S3d) on a `ConfState` being decoded holding `c` (`csDecSt`), for a
tag's field number below `2^29` and wire type below 8 (what `PbModelDecode` passes), and lists and
input together shorter than `2^63` (`csLen c + bs.length`: the packed case's `make(len, len+count)`
takes an `int` capacity): `csDecStep`, one record of `Wire.lean`'s decoder: a value of `Voters`,
`Learners`, `VotersOutgoing`, `LearnersNext` (a varint, or a length-delimited record of packed
varints) appended to its list, `AutoLeave` set to the varint's `≠ 0`, any other value skipped and kept
in the unknown fields, its tag re-encoded; the message after it and the length of the value. On an
error, the message is left in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfStateDec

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
abbrev raftpb.ConfState.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : CSC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 → csLen c + bs.length < 2 ^ 63 →
  {{ csDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match csDecStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', csDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ csDecSt l c' }}

end spec

end EtcdGrove
end Perennial
