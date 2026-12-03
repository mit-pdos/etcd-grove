/-
`(*raftpb.ConfChangeSingle).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d): on a nil `*ConfChangeSingle`, the typed nil itself; on one at `dq` holding `c` (`ccsPtsC`), a fresh
`*ConfChangeSingle` holding exactly `c`, owned whole in the decoder's state (`ccsDecSt`: `raftpb.ConfChangeSingle` has no
registered instance, whose decoded object this would be), as an `interface{}`, and the source given
back. As `Entry`'s. Lean-first.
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
abbrev raftpb.ConfChangeSingle.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CCSC),
  {{ (⌜l = null⌝ ∨ ccsPtsC (GF := GF) l dq c) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeSingle.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.ConfChangeSingle.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.ConfChangeSingle.ty) #l'⌝ ∗
        ccsDecSt l' c ∗ ccsPtsC l dq c }}

end spec

end EtcdGrove
end Perennial
