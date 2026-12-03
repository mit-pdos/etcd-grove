/-
`(*raftpb.ConfChangeV2).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into a `*ConfChangeV2` being decoded holding `c` (`cc2DecSt`): a nil `src` changes
nothing; a `src` at `dq` holding `cs` (`cc2PtsC`) is merged in (`cc2MergeC`: each field set in `src`
overwrites, `Context` copied into a fresh non-nil slice, each change merged into a fresh `ConfChangeSingle` and appended, `src`'s unknown fields appended). `src` is only read, and given back. As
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
abbrev raftpb.ConfChangeV2.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : CC2C) (src : Loc) (dq : DFrac) (cs : CC2C),
  {{ cc2DecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ cc2PtsC src dq cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); cc2DecSt l (if src = null then c else cc2MergeC c cs) ∗ (⌜src = null⌝ ∨ cc2PtsC src dq cs) }}

end spec

end EtcdGrove
end Perennial
