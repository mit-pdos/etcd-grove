/-
`(*raftpb.HardState).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`;
#37 stage S3d) on a frozen hard state holding exactly `c` (`hsRoC`): appends `c`'s encoding (`hsEnc`,
`RaftModel/Codec.lean`: the set fields in number order, then the unknown fields) to `b` and returns it
and `nil`, whatever `cached` (a `HardState` has no message field). The result may share `b`'s array
(Go's `append`): it is `b[0:N]`, or `b`'s array is owned again (`sliceKeep`). As `raftpb.Entry`'s.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateEnc
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
abbrev raftpb.HardState.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ hsRoC (GF := GF) l c ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelAppend")) (Val #b))
      (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      b' ↦* (bs ++ hsEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
