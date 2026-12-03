/-
`(*raftpb.SnapshotMetadata).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d): on a nil `*SnapshotMetadata`, the typed nil itself; on one at `dq` holding `c` (`smPtsCC`), a fresh
`*SnapshotMetadata` holding exactly `c`, owned whole in the decoder's state (`smDecSt`: `raftpb.SnapshotMetadata` has no
registered instance, whose decoded object this would be), as an `interface{}`, and the source given
back. As `Entry`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbSnapEnc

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
abbrev raftpb.SnapshotMetadata.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : SnapMetaC),
  {{ (⌜l = null⌝ ∨ smPtsCC (GF := GF) l dq c) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.SnapshotMetadata.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.SnapshotMetadata.ty) #l'⌝ ∗
        smDecSt l' c ∗ smPtsCC l dq c }}

end spec

end EtcdGrove
end Perennial
