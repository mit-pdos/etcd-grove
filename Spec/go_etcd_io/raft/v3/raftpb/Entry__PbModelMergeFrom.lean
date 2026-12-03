/-
`(*raftpb.Entry).PbModelMergeFrom(src)` (protobuf-go's `mergePointer` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d) into an entry being decoded holding `c` (`entDecSt`): a nil `src`
changes nothing; a frozen `src` holding `cs` (`entRoC`) is merged in (`entMergeC`: each field set in
`src` overwrites, `Data` copied into a fresh non-nil slice, `src`'s unknown fields appended). `src` is
only read. As `walpb.Record`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryEnc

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
abbrev raftpb.Entry.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : EntryC) (src : Loc) (cs : EntryC),
  {{ entDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ entRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Entry.ty @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); entDecSt l (if src = null then c else entMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
