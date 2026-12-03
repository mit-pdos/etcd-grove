-- The copy for the part `RaftNoAx/` of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__String.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`(*raftpb.ConfState).String()` (raftpb's generated `String`, names-only in the translation: `raftpb.toml`'s
`"!*.String"`), for `recoverSnapshot`'s log line (`zap.String("confState",
snapshot.Metadata.ConfState.String())`): **a PROPOSED hypothesis** of `recoverSnapshot`'s proof (bootstrap
restart S4-A, 2026-12-02), not proved here and not an axiom, pending review. The generated method is
`protoimpl.X.MessageStringOf(x)`, which only reads the message and prints a nil `*ConfState` as an empty one
(protobuf-go v1.36.12, `internal/impl/api_export.go`, `MessageStringOf`); the caller logs the string only, so
the spec says nothing of it. Over raft's snapshot conf state at its wire content (`csOptCC`, `PbContentOwn.lean`:
`nil`, owned, or frozen, its unknown fields kept), given back (2026-12-02, the coordinator's decision: the
snapshot's conf state is a clone of a WAL record's, which may carry unknown fields; until then `csOptA`, which
admits none).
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
