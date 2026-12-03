/-
`(*raftpb.ConfChangeSingle).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*ConfChangeSingle` being decoded holding `c` (`ccsDecSt`): a nil `src` changes
nothing; a `src` at `dq` holding `cs` (`ccsPtsC`) is merged in (`ccsMergeC`: each field set in `src`
overwrites, `src`'s unknown fields appended). `src` is only read, and given back. As
`Entry`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc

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
abbrev raftpb.ConfChangeSingle.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : CCSC) (src : Loc) (dq : DFrac) (cs : CCSC),
  {{ ccsDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ ccsPtsC src dq cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeSingle.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); ccsDecSt l (if src = null then c else ccsMergeC c cs) ∗ (⌜src = null⌝ ∨ ccsPtsC src dq cs) }}

end spec

end EtcdGrove
end Perennial
