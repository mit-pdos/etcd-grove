/-
`(*raftpb.Entry).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d): on a nil entry, the typed nil itself; on a frozen entry holding `c` (`entRoC`), a fresh
entry holding exactly `c`, the decoded object of the registered instance (`pbEntryC`'s `decC`,
`entPtsCC l' (DFrac.own 1) c`: cells owned, `Data` a fresh non-nil copy when present, the unknown fields
copied and frozen, the size cache not copied), as an `interface{}`. As `walpb.Record`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEntryEnc
public import Proof.go_etcd_io.raft.v3.PbContentOwnCore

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
abbrev raftpb.Entry.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : EntryC),
  {{ (⌜l = null⌝ ∨ entRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Entry.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.Entry.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.Entry.ty) #l'⌝ ∗
        entPtsCC l' (DFrac.own 1) c }}

end spec

end EtcdGrove
end Perennial
