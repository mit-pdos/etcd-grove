/-
`(*raftpb.ConfState).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*ConfState` being decoded holding `c` (`csDecSt`): a nil `src` changes
nothing; a `src` at `dq` holding `cs` (`csPtsCC`, `PbContentOwn.lean`; frozen at `DFrac.discard`) is merged
in (`csMergeC`, `PbSnapEnc.lean`: each repeated field appended to, `AutoLeave` copied into a fresh cell if set, `src`'s unknown fields appended). `src` is only read, and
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
abbrev raftpb.ConfState.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : CSC) (src : Loc) (dq : DFrac) (cs : CSC) (al : Bool),
  {{ csDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ csPtsCC src dq cs al) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); csDecSt l (if src = null then c else csMergeC c cs) ∗
      (⌜src = null⌝ ∨ csPtsCC src dq cs al) }}

end spec

end EtcdGrove
end Perennial
