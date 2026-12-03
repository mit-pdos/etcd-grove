/-
`(*raftpb.ConfState).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d): on a nil `*ConfState`, the typed nil itself; on one at `dq` holding `c` (`csPtsCC`), a fresh
`*ConfState` holding exactly `c`, owned whole in the decoder's state (`csDecSt`: `raftpb.ConfState` has no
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
abbrev raftpb.ConfState.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CSC) (al : Bool),
  {{ (⌜l = null⌝ ∨ csPtsCC (GF := GF) l dq c al) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.ConfState.ty) #l'⌝ ∗
        csDecSt l' c ∗ csPtsCC l dq c al }}

end spec

end EtcdGrove
end Perennial
