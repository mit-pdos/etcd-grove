/-
`(*raftpb.SnapshotMetadata).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*SnapshotMetadata` being decoded holding `c` (`smDecSt`): a nil `src` changes
nothing; a `src` at `dq` holding `cs` (`smPtsCC`, `PbContentOwn.lean`; frozen at `DFrac.discard`) is merged
in (`smMergeC`, `PbSnapEnc.lean`: a set `ConfState` merged into the destination's (allocated empty if nil, by `ConfState.PbModelMergeFrom`), `Index` and `Term` copied into fresh cells if set, `src`'s unknown fields appended). `src` is only read, and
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
abbrev raftpb.SnapshotMetadata.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : SnapMetaC) (src : Loc) (dq : DFrac) (cs : SnapMetaC),
  {{ smDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ smPtsCC src dq cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); smDecSt l (if src = null then c else smMergeC c cs) ∗
      (⌜src = null⌝ ∨ smPtsCC src dq cs) }}

end spec

end EtcdGrove
end Perennial
