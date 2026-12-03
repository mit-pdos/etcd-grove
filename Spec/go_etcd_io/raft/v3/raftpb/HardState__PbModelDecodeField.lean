/-
`(*raftpb.HardState).PbModelDecodeField(b, num, typ, depth)` (the protobuf model's decoder of one
field's value, `pbmodel_gen.go`; #37 stage S3d) on a hard state being decoded holding `c`
(`hsDecSt`), for a tag's field number below `2^29` and wire type below 8 (what `PbModelDecode`
passes): `hsDecStep`, one record of `Wire.lean`'s decoder: a known field (`Term`, `Vote`, `Commit` as
varints) written into the hard state, any other value skipped and kept in the unknown fields, its tag
re-encoded; the hard state after it and the length of the value. On an error, the hard state is left
in some state. `b` is only read. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateDec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- See the file header. -/
abbrev raftpb.HardState.PbModelDecodeField.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC) (b : GoSlice) (dq : DFrac) (bs : List w8) (num typ depth : w64),
  uint.nat num < 2 ^ 29 → uint.nat typ < 8 →
  {{ hsDecSt (GF := GF) l c ∗ b ↦*{dq} bs }}
    (App (App (App (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelDecodeField"))
      (Val #b)) (Val #num)) (Val #typ)) (Val #depth))
  {{ (k : w64) (ok : Bool), RET (PairV #k #ok); b ↦*{dq} bs ∗
      match hsDecStep c (uint.nat num) (uint.nat typ) bs with
      | none => ⌜ok = false⌝ ∗ ∃ c', hsDecSt l c'
      | some (c', r) => ⌜ok = true ∧ uint.nat k = bs.length - r.length⌝ ∗ hsDecSt l c' }}

end spec

end EtcdGrove
end Perennial
