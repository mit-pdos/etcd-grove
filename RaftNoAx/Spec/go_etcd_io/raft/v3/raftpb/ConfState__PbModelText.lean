-- The copy for the part `RaftNoAx/` of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelText.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`(*raftpb.ConfState).PbModelText()` (the protobuf model's text method, `pbtext_gen.go`): some string (`<nil>` for `nil`), the
conf state (`csOptCC`) only read.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.PbContentOwn
public import Net.Proof.models_lab.pbtext.Defs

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

/-- See the file header. -/
abbrev raftpb.ConfState.PbModelText.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (o : Option CSC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ csOptCC p dq o }}
    (App (Val (p @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelText")) (Val #()))
  {{ (s : GoString), RET #s; csOptCC p dq o }}

end spec

end EtcdGrove
end Perennial
