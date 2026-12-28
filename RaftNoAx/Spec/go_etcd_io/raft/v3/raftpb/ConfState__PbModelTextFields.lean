-- The copy for the part `RaftNoAx/` of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelTextFields.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`(*raftpb.ConfState).PbModelTextFields(e)` (the protobuf model's text method, `pbtext_gen.go`) on a `*ConfState` at `dq`
holding exactly `c` (`csPtsCC`): its fields and its unknown fields written to the encoder; the message is only read.
What is written is not said (its callers log the string).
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
abbrev raftpb.ConfState.PbModelTextFields.spec : Prop :=
  ∀ (p e : Loc) (dq : DFrac) (c : CSC) (al : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ csPtsCC p dq c al ∗
      models_lab.pbtext.ownEncoder e }}
    (App (Val (p @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelTextFields")) (Val #e))
  {{ RET #(); csPtsCC p dq c al ∗ models_lab.pbtext.ownEncoder e }}

end spec

end EtcdGrove
end Perennial
