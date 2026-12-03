/-
`(*raftpb.ConfChangeSingle).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`; #37
stage S3d) on a `*ConfChangeSingle` at `dq` holding exactly `c` (`ccsPtsC`): appends `c`'s encoding (`ccsEncC`,
`PbConfChangeEnc.lean`: the set fields in number order, then the unknown fields) to `b` and returns it
and `nil`, whatever `cached` (a `ConfChangeSingle` has no message field, so no length prefix reads a cache). The
result may share `b`'s array (Go's `append`): it is `b[0:N]`, or `b`'s array is owned again
(`sliceKeep`). The message is given back. As `Entry`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc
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
abbrev raftpb.ConfChangeSingle.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CCSC) (b : GoSlice) (bs : List w8) (cached : Bool),
  {{ ccsPtsC (GF := GF) l dq c ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeSingle.ty @!! go!"PbModelAppend")) (Val #b))
      (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      ccsPtsC l dq c ∗ b' ↦* (bs ++ ccsEncC c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
