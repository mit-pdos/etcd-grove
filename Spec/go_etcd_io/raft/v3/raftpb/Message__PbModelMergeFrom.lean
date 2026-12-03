/-
`(*raftpb.Message).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*Message` being decoded holding `c` (`msgDecSt`): a nil `src`
changes nothing; a `src` at `dq` holding `cs` with its responses owned too (`msgOwnCC`, `PbMsgEnc.lean`) is
merged in (`msgMergeC`: each scalar and `Context` set in `src` overwrites, `Context` copied into a fresh
non-nil slice, each entry merged into a fresh `Entry` (`Entry.PbModelMergeFrom`) and appended, a set
`Snapshot` merged into the destination's (allocated empty if nil, by `Snapshot.PbModelMergeFrom`), each
response merged into a fresh `Message` (by this method) and appended, `src`'s unknown fields appended).
`src` is only read, and given back. As `Snapshot`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbMsgEnc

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
abbrev raftpb.Message.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MsgT) (src : Loc) (dq dqe : DFrac) (cap : Bool) (cs : MsgC),
  {{ msgDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ msgOwnCC src dq dqe cap cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); msgDecSt l (if src = null then c else msgMergeC c cs) ∗
      (⌜src = null⌝ ∨ msgOwnCC src dq dqe cap cs) }}

end spec

end EtcdGrove
end Perennial
