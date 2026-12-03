/-
`(*raftpb.Snapshot).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*Snapshot` being decoded holding `c` (`snapDecSt`): a nil `src` changes
nothing; a `src` at `dq` holding `cs` (`ownSnapCC`, `PbContentOwn.lean`; frozen at `DFrac.discard`) is merged
in (`snapMergeC`, `PbSnapEnc.lean`: `Data` copied into a fresh non-nil slice if set, a set `Metadata` merged into the destination's (allocated empty if nil, by `SnapshotMetadata.PbModelMergeFrom`), `src`'s unknown fields appended). `src` is only read, and
given back. As `Entry`'s. Lean-first.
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
abbrev raftpb.Snapshot.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : SnapC) (src : Loc) (dq : DFrac) (cs : SnapC),
  {{ snapDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ ownSnapCC src dq cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); snapDecSt l (if src = null then c else snapMergeC c cs) ∗
      (⌜src = null⌝ ∨ ownSnapCC src dq cs) }}

end spec

end EtcdGrove
end Perennial
