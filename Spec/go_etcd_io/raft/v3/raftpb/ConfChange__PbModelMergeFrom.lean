/-
`(*raftpb.ConfChange).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*ConfChange` being decoded holding `c` (`cc1DecSt`): a nil `src` changes
nothing; a `src` at `dq` holding `cs` (`cc1PtsC`) is merged in (`cc1MergeC`: each field set in `src`
overwrites, `Context` copied into a fresh non-nil slice, `src`'s unknown fields appended). `src` is only read, and given back. As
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
abbrev raftpb.ConfChange.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : CC1C) (src : Loc) (dq : DFrac) (cs : CC1C),
  {{ cc1DecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ cc1PtsC src dq cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChange.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); cc1DecSt l (if src = null then c else cc1MergeC c cs) ∗ (⌜src = null⌝ ∨ cc1PtsC src dq cs) }}

end spec

end EtcdGrove
end Perennial
