/-
`(*raftpb.HardState).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs
it, `pbmodel_gen.go`; #37 stage S3d) into a hard state being decoded holding `c` (`hsDecSt`): a nil
`src` changes nothing; a frozen `src` holding `cs` (`hsRoC`) is merged in (`hsMergeC`: each field set
in `src` overwrites, `src`'s unknown fields appended). `src` is only read. As `raftpb.Entry`'s.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateEnc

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
abbrev raftpb.HardState.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC) (src : Loc) (cs : WalHsC),
  {{ hsDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ hsRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); hsDecSt l (if src = null then c else hsMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
