/-
`(*raftpb.ConfChangeV2).PbModelClone()` (`proto.Clone` as the protobuf model runs it, `pbmodel_gen.go`; #37
stage S3d): on a nil `*ConfChangeV2`, the typed nil itself; on one at `dq` holding `c` (`cc2PtsC`), a fresh
`*ConfChangeV2` holding exactly `c`, owned whole in the decoder's state (`cc2DecSt`: `raftpb.ConfChangeV2` has no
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
abbrev raftpb.ConfChangeV2.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CC2C),
  {{ (⌜l = null⌝ ∨ cc2PtsC (GF := GF) l dq c) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType raftpb.ConfChangeV2.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType raftpb.ConfChangeV2.ty) #l'⌝ ∗
        cc2DecSt l' c ∗ cc2PtsC l dq c }}

end spec

end EtcdGrove
end Perennial
