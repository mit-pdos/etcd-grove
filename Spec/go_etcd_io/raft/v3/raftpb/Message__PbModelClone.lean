/-
`(*raftpb.Message).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d): on a nil `*Message`, the typed nil itself; on one at `dq` holding `c` with its responses owned
too (`msgOwnCC`), a fresh `*Message` holding `c` merged into the empty message (`msgMergeC msgEmpty c`:
its fields, each entry, the snapshot and each response copied into fresh objects), owned whole in the
decoder's state (`msgDecSt`, which `msgDecSt_freeze` makes the registered `pbMessageC`'s object), as an
`interface{}`, and the source given back. As `Snapshot`'s. Lean-first.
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
abbrev raftpb.Message.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (dq dqe : DFrac) (cap : Bool) (c : MsgC),
  {{ (⌜l = null⌝ ∨ msgOwnCC (GF := GF) l dq dqe cap c) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Message.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.Message.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.Message.ty) #l'⌝ ∗
        msgDecSt l' (msgMergeC msgEmpty c) ∗ msgOwnCC l dq dqe cap c }}

end spec

end EtcdGrove
end Perennial
