-- The copy for the part `RaftNoAx/` of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__String.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`(*raftpb.ConfState).String()` (raftpb's generated `String`), for `recoverSnapshot`'s log line
(`zap.String("confState", snapshot.Metadata.ConfState.String())`): some string, `"<nil>"` for a nil `*ConfState`.
The caller logs the string only, so the spec says nothing of it. The message is only read: raft's snapshot conf state
at its wire content (`csOptCC`, `PbContentOwn.lean`: `nil`, owned, or frozen), given back. Its unknown fields are kept
(the conf state is a clone of a WAL record's, which may carry some) and are well-formed by `pbMsg`'s `ufWire`, without
which `prototext` panics on them (`marshalUnknown`). The method, `protoimpl.X.MessageStringOf(x)`, runs over the protobuf
model's text format (`models/README.md`, "The text format").
Lean-first.
-/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.PbContentOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev raftpb.ConfState.String.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (o : Option CSC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb ∗ csOptCC p dq o }}
    (App (Val (p @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; csOptCC p dq o }}

end spec

end EtcdGrove
end Perennial
