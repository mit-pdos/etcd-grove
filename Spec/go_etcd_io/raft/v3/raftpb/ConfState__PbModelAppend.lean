/-
`(*raftpb.ConfState).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`; #37
stage S3d) on a `*ConfState` at `dq` holding exactly `c` (`csPtsCC`): appends `c`'s encoding (`csEncC`,
`PbEncLoop.lean`: each element of the four unpacked repeated `uint64`s a tag and a varint, `AutoLeave` a
tag and a varint, then the unknown fields) to `b` and returns it and `nil`, whatever `cached` (a
`ConfState` has no message field, so no length prefix reads a cache). The result may share `b`'s array:
it is `b[0:N]`, or `b`'s array is owned again (`sliceKeep`). The message is given back. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc
public import Proof.go_etcd_io.raft.v3.PbCsOwn
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
abbrev raftpb.ConfState.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CSC) (al : Bool) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ csPtsCC (GF := GF) l dq c al ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelAppend")) (Val #b))
      (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      csPtsCC l dq c al ∗ b' ↦* (bs ++ csEncC c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **On an owned conf state** (`csOwnP`, 2026-12-12, pbfrac): the same append, the conf state given back
with its size cache untouched. -/
abbrev raftpb.ConfState.PbModelAppend.specOwned : Prop :=
  ∀ (l : Loc) (c : CSC) (sc : w32) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ csOwnP (GF := GF) l c sc ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelAppend")) (Val #b))
      (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      csOwnP l c sc ∗ b' ↦* (bs ++ csEncC c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
