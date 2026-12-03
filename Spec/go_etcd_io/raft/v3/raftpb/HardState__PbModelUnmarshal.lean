/-
`(*raftpb.HardState).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d): the hard state reset, then `bs` decoded into it. It succeeds (a nil
error) iff `Wire.lean`'s decoder reads `bs` (`hsDecodeC bs = some c`), leaving the hard state the
decoded object of the registered instance holding exactly `c` (`pbHsC`'s `decC`, `hsDecC l c`: the
set fields with their presence, the hidden fields owned, the unknown fields as the decoder leaves
them); otherwise it returns a non-nil error and the hard state is left in some state, of which
nothing is claimed. `b` is only read. Lean-first.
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
abbrev raftpb.HardState.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : raftpb.HardState) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match hsDecodeC bs with
      | none => ⌜err ≠ GoInterface.nil⌝
      | some c => ⌜err = GoInterface.nil⌝ ∗ hsDecC (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
